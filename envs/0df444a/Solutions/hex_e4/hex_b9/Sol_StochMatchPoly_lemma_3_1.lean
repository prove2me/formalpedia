-- Prove2me | solution 1 for StochMatchPoly.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:37:55.753033+00:00
-- url     : https://prove2.me/submissions/fba26e43-3f77-410d-bdd2-faca04ca914e

import Mathlib
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw
import Definitions.hex_22.hex_02.Def_StochMatchPoly_perturbedCover
import Definitions.hex_2c.hex_8f.Def_StochMatchPoly_IsRandMatching
import Theorems.hex_5e.hex_aa.Thm_StochMatchPoly_eq_7
import Theorems.hex_6a.hex_34.Thm_StochMatchPoly_lemma_3_3
universe u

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

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory

namespace StochMatchPoly.Dev.Com

open StochMatchPoly

variable {V : Type*} [Fintype V]

/-- Tie-breaking vertex weights with distinct subset sums. -/
noncomputable def tb (v : V) : ℝ := 2 ^ (Fintype.equivFin V v : ℕ)

def LexP (S : Finset (Sym2 V)) (R : Finset (Sym2 V) → Finset (Sym2 V) → Prop)
    (M : Finset (Sym2 V)) : Prop :=
  (M ⊆ S ∧ IsMatchingSet M) ∧ ∀ L, L ⊆ S → IsMatchingSet L →
    R L M ∧ (R M L → coverScore tb L ≤ coverScore tb M)

noncomputable def pick (S : Finset (Sym2 V)) (R : Finset (Sym2 V) → Finset (Sym2 V) → Prop) :
    Finset (Sym2 V) :=
  if h : ∃ M, LexP S R M then h.choose else ∅

/-- A deterministic, measurable choice of an optimal matching. -/
noncomputable def chosen (S : Finset (Sym2 V)) (w : V → ℝ) : Finset (Sym2 V) :=
  pick S (fun L L' => coverScore w L ≤ coverScore w L')

lemma exists_lex (S : Finset (Sym2 V)) (w : V → ℝ) :
    ∃ M, LexP S (fun L L' => coverScore w L ≤ coverScore w L') M := by
  obtain ⟨M0, hM0, mM0, _, opt0⟩ := exists_optScore S w
  set P := S.powerset.filter (fun L => IsMatchingSet L ∧ coverScore w M0 ≤ coverScore w L) with hP
  have hne : P.Nonempty := ⟨M0, by simp [hP, hM0, mM0]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image P (coverScore tb) hne
  rw [hP, Finset.mem_filter, Finset.mem_powerset] at hM
  refine ⟨M, ⟨hM.1, hM.2.1⟩, fun L hL mL => ⟨(opt0 L hL mL).trans hM.2.2, fun h => ?_⟩⟩
  refine hmax L ?_
  rw [hP, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hL, mL, hM.2.2.trans h⟩

lemma chosen_spec (S : Finset (Sym2 V)) (w : V → ℝ) :
    LexP S (fun L L' => coverScore w L ≤ coverScore w L') (chosen S w) := by
  unfold chosen pick
  rw [dif_pos (exists_lex S w)]
  exact (exists_lex S w).choose_spec

lemma meas_chosen_comp {α : Type*} (S : Finset (Sym2 V)) (θ : V → ℝ)
    (g : Finset (Sym2 V) → α) [MeasurableSpace α] :
    Measurable (fun ξ : V → ℝ => g (chosen S (θ + ξ))) := by
  have h1 : Measurable (fun ξ : V → ℝ => fun L L' : Finset (Sym2 V) =>
      coverScore (θ + ξ) L ≤ coverScore (θ + ξ) L') := by
    refine measurable_pi_lambda _ fun L => measurable_pi_lambda _ fun L' => ?_
    exact measurableSet_setOf.1 (measurableSet_le (meas_coverScore θ L) (meas_coverScore θ L'))
  have h2 : Measurable (fun R : Finset (Sym2 V) → Finset (Sym2 V) → Prop => g (pick S R)) :=
    measurable_of_finite _
  exact h2.comp h1

/-- For generic weights the indicator is membership in the covered set of the chosen matching. -/
lemma ci_eq_chosen (S : Finset (Sym2 V)) (w : V → ℝ) (hw : IsGeneric w) (v : V) :
    coverIndicator S w v = if v ∈ covered (chosen S w) then 1 else 0 :=
  ci_eq_of_generic S w hw _ (chosen_spec S w).1.1 (chosen_spec S w).1.2
    (fun L hL mL => ((chosen_spec S w).2 L hL mL).1) v

end StochMatchPoly.Dev.Com
end

section
open Classical MeasureTheory Filter


namespace StochMatchPoly.Dev.L31

open StochMatchPoly Dev.Com

variable {V : Type*} [Fintype V]

/-- The randomized matching algorithm of the offsets `θ`. -/
noncomputable def piθ (E : Finset (Sym2 V)) (θ : V → ℝ) (S M : Finset (Sym2 V)) : ℝ :=
  if S ⊆ E then (xiLaw V).real {ξ | chosen S (θ + ξ) = M} else 0

lemma piθ_mem (E : Finset (Sym2 V)) (θ : V → ℝ) (S M : Finset (Sym2 V)) :
    piθ E θ S M ∈ Set.Icc (0:ℝ) 1 := by
  unfold piθ
  split_ifs
  · exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma meas_fib (S M : Finset (Sym2 V)) (θ : V → ℝ) :
    MeasurableSet {ξ : V → ℝ | chosen S (θ + ξ) = M} := by
  have : Measurable (fun ξ : V → ℝ => chosen S (θ + ξ) = M) :=
    meas_chosen_comp S θ (fun N => N = M)
  exact measurableSet_setOf.2 this

lemma piθ_sum (E : Finset (Sym2 V)) (θ : V → ℝ) (S : Finset (Sym2 V)) (hS : S ⊆ E)
    (f : Finset (Sym2 V) → ℝ) :
    ∑ M ∈ S.powerset, piθ E θ S M * f M = ∫ ξ, f (chosen S (θ + ξ)) ∂(xiLaw V) := by
  have e : (fun ξ : V → ℝ => f (chosen S (θ + ξ))) = fun ξ =>
      ∑ M ∈ S.powerset, Set.indicator {ξ | chosen S (θ + ξ) = M} (fun _ => f M) ξ := by
    funext ξ
    rw [Finset.sum_eq_single_of_mem (chosen S (θ + ξ))
      (Finset.mem_powerset.2 (chosen_spec S _).1.1)]
    · rw [Set.indicator_of_mem (s := {ξ' | chosen S (θ + ξ') = chosen S (θ + ξ)}) (by rfl)]
    · intro M _ hM
      exact Set.indicator_of_notMem (s := {ξ' | chosen S (θ + ξ') = M}) (fun h => hM h.symm) _
  rw [e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun M _ => ?_
    rw [integral_indicator_const _ (meas_fib S M θ), smul_eq_mul, piθ, if_pos hS]
  · intro M _
    exact (integrable_const _).indicator (meas_fib S M θ)

lemma piθ_rand (E : Finset (Sym2 V)) (θ : V → ℝ) : IsRandMatching E (piθ E θ) := by
  intro S hS
  refine ⟨fun M => (piθ_mem E θ S M).1, ?_, fun M hM => ?_⟩
  · have := piθ_sum E θ S hS (fun _ => 1)
    simpa using this
  · by_contra h
    apply hM
    have : {ξ : V → ℝ | chosen S (θ + ξ) = M} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ξ hξ => h ?_
      rw [← (hξ : chosen S (θ + ξ) = M)]
      exact (chosen_spec S _).1
    rw [piθ, if_pos hS, this, measureReal_empty]

lemma marg_piθ (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (θ : V → ℝ) (v : V) :
    marg q E (piθ E θ) v = mθ q E θ v := by
  unfold marg jointExpect mθ pertExpect
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [piθ_sum E θ S (Finset.mem_powerset.1 hS) (fun M => coverInd M v)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_generic θ] with ξ hξ
  rw [ci_eq_chosen S _ hξ v]
  rfl

lemma cov_piθ (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (θ : V → ℝ) (u v : V) :
    covCover q E (piθ E θ) u v = covθ q E θ u v := by
  unfold covCover covθ
  rw [marg_piθ, marg_piθ]
  congr 1
  unfold jointExpect pertExpect
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [piθ_sum E θ S (Finset.mem_powerset.1 hS) (fun M => coverInd M u * coverInd M v)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_generic θ] with ξ hξ
  rw [ci_eq_chosen S _ hξ u, ci_eq_chosen S _ hξ v]
  rfl

/-- The update sequence of Lemma 3.3. -/
noncomputable def seqθ (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (s : V → ℝ) (ρ : ℝ) : ℕ → V → ℝ
  | 0 => 0
  | k + 1 =>
    if h : ∃ v, ρ < |s v - mθ q E (seqθ q E s ρ k) v| then
      Function.update (seqθ q E s ρ k) h.choose
        (seqθ q E s ρ k h.choose + (s h.choose - mθ q E (seqθ q E s ρ k) h.choose))
    else seqθ q E s ρ k

lemma card_covered_le (M : Finset (Sym2 V)) : (covered M).card ≤ 2 * M.card := by
  have sub : covered M ⊆ M.biUnion fun e => Finset.univ.filter fun v => v ∈ e := by
    intro v hv
    simpa [covered] using hv
  have two : ∀ e : Sym2 V, (Finset.univ.filter fun v => v ∈ e).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      refine (Finset.card_le_card (t := {a, b}) fun v hv => ?_).trans Finset.card_le_two
      simpa using hv
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul M _ 2 fun e _ => two e).trans ?_
  rw [smul_eq_mul, mul_comm]

lemma sum_marg_le (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1)
    (π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) (hπ : IsRandMatching E π) :
    ∑ v, marg q E π v ≤ 2 * expectedSize q E π := by
  unfold marg expectedSize jointExpect
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (edgeWeight_nonneg q E S hq)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((hπ S (Finset.mem_powerset.1 hS)).1 M)
  have : ∑ v, coverInd M v = ((covered M).card : ℝ) := by
    simp [coverInd, Finset.sum_ite_mem]
  rw [this]
  show ((covered M).card : ℝ) ≤ 2 * (M.card : ℝ)
  exact_mod_cast card_covered_le M

end StochMatchPoly.Dev.L31

namespace StochMatchPoly

open Dev.L31 Filter in
theorem chk_lemma_3_1 : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : Sym2 V → ℝ),
      (∀ e ∈ G.edgeFinset, 0 ≤ q e ∧ q e ≤ 1) →
      ∀ π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ, IsRandMatching G.edgeFinset π →
      ∃ π' : Finset (Sym2 V) → Finset (Sym2 V) → ℝ, IsRandMatching G.edgeFinset π' ∧
        (∀ v, marg q G.edgeFinset π' v = marg q G.edgeFinset π v) ∧
        ∑ u, ∑ v, |covCover q G.edgeFinset π' u v| ≤ C * expectedSize q G.edgeFinset π := by
  refine ⟨16, by norm_num, ?_⟩
  intro V _ G q hq π hπ
  set s := marg q G.edgeFinset π with hs
  set ρ : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 2) with hρ
  have ρ0 : ∀ k, 0 < ρ k := fun k => by simp only [hρ]; positivity
  have ρ1 : ∀ k, ρ k < 1 := fun k => by
    simp only [hρ]
    rw [div_lt_one (by positivity)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have ex : ∀ k, ∃ θ : V → ℝ, ∀ v, |mθ q G.edgeFinset θ v - s v| ≤ ρ k := by
    intro k
    obtain ⟨K, _, _, h, _⟩ := lemma_3_3 G q hq π hπ s hs (ρ k) (ρ0 k) (ρ1 k)
      (seqθ q G.edgeFinset s (ρ k)) rfl (fun n => by
        constructor
        · intro h
          refine ⟨h.choose, h.choose_spec, ?_⟩
          rw [seqθ, dif_pos h]
        · intro h
          rw [seqθ, dif_neg h])
    exact ⟨_, h⟩
  choose θ hθ using ex
  set P : ℕ → Finset (Sym2 V) → Finset (Sym2 V) → ℝ := fun k => piθ G.edgeFinset (θ k) with hP
  have compact : IsCompact (Set.univ.pi fun _ : Finset (Sym2 V) =>
      Set.univ.pi fun _ : Finset (Sym2 V) => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨π', _, φ, hφ, hlim⟩ := compact.tendsto_subseq (x := P)
    (fun k S _ M _ => piθ_mem _ _ S M)
  have lim : ∀ S M, Tendsto (fun k => P (φ k) S M) atTop (nhds (π' S M)) := fun S M =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim S) M
  have rand : IsRandMatching G.edgeFinset π' := by
    intro S hS
    have R := fun k => piθ_rand G.edgeFinset (θ (φ k)) S hS
    refine ⟨fun M => ge_of_tendsto' (lim S M) fun k => (R k).1 M, ?_, fun M hM => ?_⟩
    · have t : Tendsto (fun k => ∑ M ∈ S.powerset, P (φ k) S M) atTop
          (nhds (∑ M ∈ S.powerset, π' S M)) := tendsto_finsetSum _ fun M _ => lim S M
      have c : (fun k => ∑ M ∈ S.powerset, P (φ k) S M) = fun _ => (1:ℝ) :=
        funext fun k => (R k).2.1
      rw [c] at t
      exact tendsto_nhds_unique t tendsto_const_nhds
    · by_contra h
      apply hM
      have c : (fun k => P (φ k) S M) = fun _ => (0:ℝ) := by
        funext k
        by_contra h'
        exact h ((R k).2.2 M h')
      have t := lim S M
      rw [c] at t
      exact tendsto_nhds_unique t tendsto_const_nhds
  have jl : ∀ f : Finset (Sym2 V) → Finset (Sym2 V) → ℝ,
      Tendsto (fun k => jointExpect q G.edgeFinset (P (φ k)) f) atTop
        (nhds (jointExpect q G.edgeFinset π' f)) := by
    intro f
    unfold jointExpect
    exact tendsto_finsetSum _ fun S _ => Tendsto.const_mul _
      (tendsto_finsetSum _ fun M _ => (lim S M).mul_const _)
  have ml : ∀ v, Tendsto (fun k => marg q G.edgeFinset (P (φ k)) v) atTop
      (nhds (marg q G.edgeFinset π' v)) := fun v => jl _
  have cl : ∀ u v, Tendsto (fun k => covCover q G.edgeFinset (P (φ k)) u v) atTop
      (nhds (covCover q G.edgeFinset π' u v)) := fun u v =>
    (jl _).sub ((ml u).mul (ml v))
  have ρl : Tendsto (fun k => ρ (φ k)) atTop (nhds 0) := by
    have : Tendsto ρ atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun k => ?_
      simp only [Function.comp, hρ]
      push_cast
      ring
    exact this.comp hφ.tendsto_atTop
  have ms : ∀ v, Tendsto (fun k => marg q G.edgeFinset (P (φ k)) v) atTop (nhds (s v)) := by
    intro v
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ρl
    rw [Real.norm_eq_abs]
    simp only [hP, marg_piθ]
    exact hθ (φ k) v
  have meq : ∀ v, marg q G.edgeFinset π' v = s v := fun v =>
    tendsto_nhds_unique (ml v) (ms v)
  refine ⟨π', rand, meq, ?_⟩
  have bound : ∀ k, ∑ u, ∑ v, |covCover q G.edgeFinset (P (φ k)) u v| ≤
      8 * ∑ i, marg q G.edgeFinset (P (φ k)) i := by
    intro k
    simp only [hP, cov_piθ, marg_piθ]
    exact eq_7 G q hq (θ (φ k))
  have t1 : Tendsto (fun k => ∑ u, ∑ v, |covCover q G.edgeFinset (P (φ k)) u v|) atTop
      (nhds (∑ u, ∑ v, |covCover q G.edgeFinset π' u v|)) :=
    tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => (cl u v).abs
  have t2 : Tendsto (fun k => 8 * ∑ i, marg q G.edgeFinset (P (φ k)) i) atTop
      (nhds (8 * ∑ i, s i)) :=
    (tendsto_finsetSum _ fun i _ => ms i).const_mul 8
  refine (le_of_tendsto_of_tendsto' t1 t2 bound).trans ?_
  have := sum_marg_le q _ hq π hπ
  rw [← hs] at this
  linarith

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_lemma_3_1 := @StochMatchPoly.chk_lemma_3_1
