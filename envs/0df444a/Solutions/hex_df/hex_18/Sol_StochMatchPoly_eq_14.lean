-- Prove2me | solution 1 for StochMatchPoly.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:17:37.222291+00:00
-- url     : https://prove2.me/submissions/2ec9dfbd-8375-49fb-89b0-f62488555bb0

import Mathlib
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw
import Definitions.hex_22.hex_02.Def_StochMatchPoly_perturbedCover

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

noncomputable def unif : Measure ℝ := (2 : ENNReal)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1) 1)

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : NullSingletonClass unif := by
  constructor
  intro x
  rw [unif, Measure.smul_apply, measure_singleton, smul_zero]

lemma xiLaw_eq : xiLaw V = Measure.pi fun _ : V => unif := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [xiLaw, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [unif, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

instance : IsProbabilityMeasure (xiLaw V) := by
  rw [xiLaw_eq]; infer_instance

lemma mp_update (v : V) :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2)
      ((xiLaw V).prod unif) (xiLaw V) := by
  have hm : Measurable (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2) := by
    apply measurable_pi_lambda
    intro a
    by_cases h : a = v
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply a).comp measurable_fst
  refine ⟨hm, ?_⟩
  rw [xiLaw_eq]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : (V → ℝ) × ℝ => Function.update p.1 v p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s v Set.univ)) ×ˢ s v := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro a
        by_cases ha : a = v
        · subst ha; simp
        · rw [Function.update_of_ne ha]
          simpa [Function.update_of_ne ha] using h a
      · simpa using h v
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a = v
      · subst ha; simpa using h2
      · rw [Function.update_of_ne ha]
        simpa [Function.update_of_ne ha] using h1 a
  rw [this, Measure.prod_prod, Measure.pi_pi]
  have e : (fun i => unif (Function.update s v Set.univ i)) =
      Function.update (fun i => unif (s i)) v 1 := by
    funext i
    by_cases hi : i = v
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [e, Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, mul_comm,
    Finset.sdiff_singleton_eq_erase]
  exact Finset.mul_prod_erase Finset.univ (fun i => unif (s i)) (Finset.mem_univ v)

lemma meas_coverScore (θ : V → ℝ) (L : Finset (Sym2 V)) :
    Measurable (fun ξ : V → ℝ => coverScore (θ + ξ) L) := by
  unfold coverScore
  apply Finset.measurable_sum
  intro v _
  simp only [Pi.add_apply]
  exact measurable_const.add (measurable_pi_apply v)

lemma meas_ci (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) :
    Measurable (fun ξ : V → ℝ => coverIndicator S (θ + ξ) v) := by
  unfold coverIndicator
  refine Measurable.ite ?_ measurable_const measurable_const
  apply Measurable.setOf
  refine Measurable.exists fun L => ?_
  refine Measurable.and measurable_const (Measurable.and measurable_const
    (Measurable.and measurable_const ?_))
  refine Measurable.forall fun L' => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const
    (Measurable.imp measurable_const ?_))
  exact Measurable.lt (meas_coverScore θ L') (meas_coverScore θ L)

lemma ci_cases (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) :
    coverIndicator S w v = 0 ∨ coverIndicator S w v = 1 := by
  unfold coverIndicator
  split_ifs <;> simp

lemma ci_nonneg (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) : 0 ≤ coverIndicator S w v := by
  rcases ci_cases S w v with h | h <;> rw [h]; norm_num

lemma ci_le_one (S : Finset (Sym2 V)) (w : V → ℝ) (v : V) : coverIndicator S w v ≤ 1 := by
  rcases ci_cases S w v with h | h <;> rw [h]; norm_num

lemma int_ci (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) (μ : Measure (V → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun ξ : V → ℝ => coverIndicator S (θ + ξ) v) μ := by
  refine Integrable.of_bound (meas_ci S θ v).aestronglyMeasurable 1 (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ci_nonneg _ _ _)]
  exact ci_le_one _ _ _

lemma edgeWeight_nonneg (q : Sym2 V → ℝ) (E S : Finset (Sym2 V))
    (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1) : 0 ≤ edgeWeight q E S := by
  unfold edgeWeight
  refine Finset.prod_nonneg fun e he => ?_
  split_ifs
  · exact (hq e he).1
  · linarith [(hq e he).2]

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

lemma ae_tie_ne (θ : V → ℝ) (A B : Finset V) (v : V) (hvA : v ∈ A) (hvB : v ∉ B) :
    ∀ᵐ ξ ∂(xiLaw V), ∑ u ∈ A, (θ + ξ) u ≠ ∑ u ∈ B, (θ + ξ) u := by
  have m : ∀ C : Finset V, Measurable (fun ξ : V → ℝ => ∑ u ∈ C, (θ + ξ) u) := by
    intro C
    refine Finset.measurable_sum _ fun u _ => ?_
    simp only [Pi.add_apply]
    exact measurable_const.add (measurable_pi_apply u)
  have hN : MeasurableSet {ξ : V → ℝ | ∑ u ∈ A, (θ + ξ) u = ∑ u ∈ B, (θ + ξ) u} :=
    measurableSet_eq_fun (m A) (m B)
  rw [ae_iff]
  simp only [not_not]
  have h := mp_update (V := V) v
  rw [← h.measure_preimage hN.nullMeasurableSet, Measure.prod_apply (h.measurable hN)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ξ => ?_)
  refine Set.Subsingleton.measure_zero ?_ _
  intro t ht t' ht'
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht ht'
  have key : ∀ s : ℝ, ∑ u ∈ A, (θ + Function.update ξ v s) u - ∑ u ∈ B, (θ + Function.update ξ v s) u
      = ∑ u ∈ A, (θ + Function.update ξ v 0) u - ∑ u ∈ B, (θ + Function.update ξ v 0) u + s := by
    intro s
    have e : ∀ u, (θ + Function.update ξ v s) u =
        (θ + Function.update ξ v 0) u + if u = v then s else 0 := by
      intro u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hvA, if_neg hvB]
    ring
  have a := key t
  have b := key t'
  rw [ht, sub_self] at a
  rw [ht', sub_self] at b
  linarith

lemma ae_generic (θ : V → ℝ) : ∀ᵐ ξ ∂(xiLaw V), IsGeneric (θ + ξ) := by
  unfold IsGeneric
  rw [ae_all_iff]
  intro A
  rw [ae_all_iff]
  intro B
  by_cases hAB : A = B
  · exact ae_of_all _ fun _ h => absurd hAB h
  have : ∃ v, (v ∈ A ∧ v ∉ B) ∨ (v ∈ B ∧ v ∉ A) := by
    by_contra hc
    push Not at hc
    exact hAB (Finset.ext fun v => ⟨(hc v).1, (hc v).2⟩)
  obtain ⟨v, h | h⟩ := this
  · filter_upwards [ae_tie_ne θ A B v h.1 h.2] with ξ hξ _ using hξ
  · filter_upwards [ae_tie_ne θ B A v h.1 h.2] with ξ hξ _ using hξ.symm

lemma ae_cube : ∀ᵐ ξ ∂(xiLaw V), ∀ v : V, ξ v ∈ Set.Icc (-1:ℝ) 1 := by
  rw [ae_all_iff]
  intro v
  rw [xiLaw_eq]
  have h1 : ∀ᵐ t ∂unif, t ∈ Set.Icc (-1:ℝ) 1 := by
    unfold unif
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  exact (measurePreserving_eval (fun _ : V => unif) v).quasiMeasurePreserving.ae h1

/-- For generic weights the indicator is membership in the covered set of any optimal matching. -/
lemma ci_eq_of_generic (S : Finset (Sym2 V)) (w : V → ℝ) (hw : IsGeneric w)
    (M : Finset (Sym2 V)) (hM : M ⊆ S) (mM : IsMatchingSet M)
    (opt : ∀ L ⊆ S, IsMatchingSet L → coverScore w L ≤ coverScore w M) (v : V) :
    coverIndicator S w v = if v ∈ covered M then 1 else 0 := by
  unfold coverIndicator
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨L, hL, mL, hv, h⟩
    by_contra hvM
    exact absurd (h M hM mM hvM) (not_lt.2 (opt L hL mL))
  · intro hv
    refine ⟨M, hM, mM, hv, fun L hL mL hvL => lt_of_le_of_ne (opt L hL mL) ?_⟩
    exact hw (covered L) (covered M) (fun h => hvL (h ▸ hv))

lemma matchings_ne (S : Finset (Sym2 V)) : (S.powerset.filter IsMatchingSet).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp [IsMatchingSet]⟩⟩

lemma le_optScore (S : Finset (Sym2 V)) (w : V → ℝ) (L : Finset (Sym2 V)) (hL : L ⊆ S)
    (mL : IsMatchingSet L) : coverScore w L ≤ optScore S w :=
  Finset.le_sup' (coverScore w) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hL, mL⟩)

lemma exists_optScore (S : Finset (Sym2 V)) (w : V → ℝ) :
    ∃ M ⊆ S, IsMatchingSet M ∧ coverScore w M = optScore S w ∧
      ∀ L ⊆ S, IsMatchingSet L → coverScore w L ≤ coverScore w M := by
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup' (matchings_ne S) (coverScore w)
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  have h' : coverScore w M = optScore S w := h.symm
  exact ⟨M, hM.1, hM.2, h', fun L hL mL => h' ▸ le_optScore S w L hL mL⟩

lemma meas_optScore (S : Finset (Sym2 V)) (θ : V → ℝ) :
    Measurable (fun ξ : V → ℝ => optScore S (θ + ξ)) := by
  have e : (fun ξ : V → ℝ => optScore S (θ + ξ)) =
      (S.powerset.filter IsMatchingSet).sup' (matchings_ne S)
        (fun L ξ => coverScore (θ + ξ) L) := by
    funext ξ
    rw [Finset.sup'_apply]
    rfl
  rw [e]
  exact Finset.measurable_sup' _ fun L _ => meas_coverScore θ L

lemma abs_coverScore_le (θ ξ : V → ℝ) (h : ∀ v, ξ v ∈ Set.Icc (-1:ℝ) 1) (L : Finset (Sym2 V)) :
    |coverScore (θ + ξ) L| ≤ ∑ v, (|θ v| + 1) := by
  unfold coverScore
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun v => by positivity)
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  exact abs_le.2 (h v)

lemma int_optScore (S : Finset (Sym2 V)) (θ : V → ℝ) :
    Integrable (fun ξ : V → ℝ => optScore S (θ + ξ)) (xiLaw V) := by
  refine Integrable.of_bound (meas_optScore S θ).aestronglyMeasurable (∑ v, (|θ v| + 1)) ?_
  filter_upwards [ae_cube (V := V)] with ξ hξ
  obtain ⟨M, _, _, h, _⟩ := exists_optScore S (θ + ξ)
  rw [← h]
  exact abs_coverScore_le θ ξ hξ M

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.E14

open StochMatchPoly Dev.Com

variable {V : Type*} [Fintype V]

lemma per_S (S : Finset (Sym2 V)) (θ : V → ℝ) (v : V) (h : ℝ) :
    ∫ ξ, optScore S (Function.update θ v (θ v + h) + ξ) ∂(xiLaw V) -
      ∫ ξ, optScore S (θ + ξ) ∂(xiLaw V) ≤
      h * ∫ ξ, coverIndicator S (Function.update θ v (θ v + h) + ξ) v ∂(xiLaw V) := by
  set θ' := Function.update θ v (θ v + h) with hθ'
  have i1 := int_optScore S θ'
  have i2 := int_optScore S θ
  have i3 := (int_ci S θ' v (xiLaw V)).const_mul h
  have i12 : Integrable (fun ξ => optScore S (θ' + ξ) - optScore S (θ + ξ)) (xiLaw V) := i1.sub i2
  rw [← integral_sub i1 i2, ← integral_const_mul]
  refine integral_mono_ae i12 i3 ?_
  filter_upwards [ae_generic θ'] with ξ hξ
  obtain ⟨M, hM, mM, hs, opt⟩ := exists_optScore S (θ' + ξ)
  rw [ci_eq_of_generic S _ hξ M hM mM opt, ← hs]
  have h2 := le_optScore S (θ + ξ) M hM mM
  have e : coverScore (θ' + ξ) M = coverScore (θ + ξ) M + if v ∈ covered M then h else 0 := by
    unfold coverScore
    have : ∀ u, (θ' + ξ) u = (θ + ξ) u + if u = v then h else 0 := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hθ']; ring
      · simp [hθ', hu]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [e, mul_ite, mul_one, mul_zero]
  linarith

end StochMatchPoly.Dev.E14

namespace StochMatchPoly

theorem chk_eq_14 {V : Type*} [Fintype V] (G : SimpleGraph V) (q : Sym2 V → ℝ)
    (hq : ∀ e ∈ G.edgeFinset, 0 ≤ q e ∧ q e ≤ 1) (s θ : V → ℝ) (v : V) (h : ℝ) :
    Ψ q G.edgeFinset s (Function.update θ v (θ v + h)) - Ψ q G.edgeFinset s θ ≤
      h * (mθ q G.edgeFinset (Function.update θ v (θ v + h)) v - s v) := by
  have lin : ∑ u, Function.update θ v (θ v + h) u * s u = ∑ u, θ u * s u + h * s v := by
    have : ∀ u, Function.update θ v (θ v + h) u * s u =
        θ u * s u + if u = v then h * s v else 0 := by
      intro u
      by_cases hu : u = v
      · subst hu; simp; ring
      · simp [hu]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have main : Fθ q G.edgeFinset (Function.update θ v (θ v + h)) - Fθ q G.edgeFinset θ ≤
      h * mθ q G.edgeFinset (Function.update θ v (θ v + h)) v := by
    unfold Fθ mθ pertExpect
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Dev.E14.per_S S θ v h)
      (Dev.Com.edgeWeight_nonneg q _ S hq)
  unfold Ψ
  rw [lin, mul_sub]
  linarith

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_eq_14 := @StochMatchPoly.chk_eq_14
