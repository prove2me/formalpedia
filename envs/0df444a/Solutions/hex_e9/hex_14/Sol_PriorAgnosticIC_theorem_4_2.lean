-- Prove2me | solution 1 for PriorAgnosticIC.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:59:37.489033+00:00
-- url     : https://prove2.me/submissions/3800b5af-be03-4c43-bc85-014c90470ab7

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41
import Definitions.hex_4d.hex_89.Def_PriorAgnosticIC_etaVal

import Theorems.hex_bd.hex_df.Thm_PriorAgnosticIC_lemma_4_3
import Theorems.hex_83.hex_a2.Thm_PriorAgnosticIC_lemma_4_4
import Theorems.hex_5a.hex_d6.Thm_PriorAgnosticIC_lemma_4_5
import Theorems.hex_94.hex_00.Thm_PriorAgnosticIC_lemma_4_6

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory ProbabilityTheory PriorAgnosticIC

variable {A : Type*} [Fintype A] {T : ℕ}

private lemma seq_nn (alg : BanditAlg A) (u : Fin T → A → ℝ) (I : Fin T → A) :
    0 ≤ seqProb alg u I :=
  Finset.prod_nonneg fun _ _ => alg.prob_nonneg _ _ _ _

private lemma seq_meas (alg : BanditAlg A) (I : Fin T → A) :
    Measurable (fun u => seqProb alg u I) := by
  unfold seqProb
  refine Finset.measurable_prod _ fun t _ => ?_
  exact (alg.prob_measurable _ _ _).comp (measurable_pi_lambda _ fun s =>
    (measurable_pi_apply _).comp (measurable_pi_apply _))

private lemma seq_le (alg : BanditAlg A) (u : Fin T → A → ℝ) (I : Fin T → A) :
    seqProb alg u I ≤ 1 := by
  unfold seqProb
  refine Finset.prod_le_one (fun _ _ => alg.prob_nonneg _ _ _ _) fun t _ => ?_
  exact (Finset.single_le_sum (f := alg.prob t (fun s => I (Fin.castLE t.isLt.le s))
    (fun s => u (Fin.castLE t.isLt.le s) (I (Fin.castLE t.isLt.le s))))
    (fun _ _ => alg.prob_nonneg _ _ _ _) (Finset.mem_univ (I t))).trans
      (alg.prob_sum_one _ _ _).le

private lemma avg_int {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (alg : BanditAlg A) {u v : Ω → Fin T → A → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hb : ∀ᵐ p ∂Q, ∀ t a, v p t a ∈ Set.Icc (0 : ℝ) 1)
    (F : (Fin T → A → ℝ) → (Fin T → A) → ℝ) (hf : ∀ I, Continuous fun x => F x I) :
    Integrable (fun p => ∑ I, seqProb alg (u p) I * F (v p) I) Q := by
  refine integrable_finsetSum _ fun I _ => ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin T → A → ℝ)) (b := 1)).exists_bound_of_continuousOn (hf I).continuousOn
  refine Integrable.of_bound (((seq_meas alg I).comp hu).mul
    ((hf I).measurable.comp hv)).aestronglyMeasurable C ?_
  filter_upwards [hb] with p hp
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (seq_nn alg _ I)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (seq_le alg _ I)).trans
    (hC _ ⟨fun t a => (hp t a).1, fun t a => (hp t a).2⟩)

private lemma first_ae {P : Measure (Fin T → A → ℝ)} [IsProbabilityMeasure P]
    {κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)} [IsMarkovKernel κ]
    {p : (Fin T → A → ℝ) → Prop} (h : ∀ᵐ μ ∂P, p μ) : ∀ᵐ z ∂(P ⊗ₘ κ), p z.1 := by
  apply ae_of_ae_map measurable_fst.aemeasurable
  change ∀ᵐ μ ∂(P ⊗ₘ κ).fst, p μ
  rwa [Measure.fst_compProd]

private noncomputable def payoff [DecidableEq A] (D : Fin T → ℝ) (σ : A → A) (a : A)
    (μ : Fin T → A → ℝ) (I : Fin T → A) : ℝ :=
  ∑ t, D t * μ t (σ (I t)) * (if I t = a then 1 else 0)

private noncomputable def mass [DecidableEq A] (D : Fin T → ℝ) (a : A) (I : Fin T → A) : ℝ :=
  ∑ t, D t * (if I t = a then 1 else 0)

private lemma pay_bound [DecidableEq A] {D : Fin T → ℝ} (hd : IsTemporalBelief D)
    (σ : A → A) (a : A) {μ : Fin T → A → ℝ} (hm : ∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1)
    (I : Fin T → A) : 0 ≤ payoff D σ a μ I ∧ payoff D σ a μ I ≤ mass D a I := by
  constructor
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hd.1 t) (hm _ _).1)
      (by split <;> norm_num)
  · exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hd.1 t) (hm _ _).2) (by split <;> norm_num)

private lemma ratio {x p d α N L : ℝ} (hp : 0 < p) (hN : 0 ≤ N) (hx : x * p ≤ N)
    (hd : 0 < d) (hl : α * (1 - L / d) ≤ p) :
    (x : WithTop ℝ) ≤ etaVal (N * d) (α * (d - L)) := by
  unfold etaVal
  split
  · rename_i h
    apply WithTop.coe_le_coe.mpr
    rw [le_div_iff₀ h]
    rcases le_total x 0 with hn | hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn h.le).trans (mul_nonneg hN hd.le)
    have hh : α * (d - L) ≤ p * d := by
      have hu := mul_le_mul_of_nonneg_right hl hd.le
      field_simp at hu
      linarith
    exact (mul_le_mul_of_nonneg_left hh hn).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx hd.le)
  · exact le_top

private lemma incentive [DecidableEq A] [Nonempty A] {α Δ ρ R N : ℝ}
    {P : Measure (Fin T → A → ℝ)} {κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)}
    {D : Fin T → ℝ} {alg : BanditAlg A} (hα : 0 < α) (hΔ : 0 < Δ)
    (hP : IsRewardBelief P) (hκ : IsRewardModel κ) (hD : IsTemporalBelief D)
    (h41 : Assumption41 P D α Δ) (h42 : Assumption42 P ρ) (hR : ExtRegretGuarantee alg D R)
    (hbound : ∀ μ : Fin T → A → ℝ, (∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) → IsRhoSlow μ ρ →
      ∀ ν, IsRewardLaw μ ν → ∀ f : A → A,
        transcriptExp alg ν (fun _ I => ∑ t, D t * (μ t (f (I t)) - μ t (I t))) ≤ N) :
    let d := Δ - 2 * ρ * psiMax D
    let c := concTerm (Fintype.card A) D
    IsApproxICAgent alg P κ D (epsMin (etaVal (N * d) (α * (d - R - c)))
      (etaVal (N * Δ) (α * (Δ - (R + c + 2 * ρ * phiD D))))) := by
  intro d c σ a hp
  let _ := hP.1
  let _ := hκ.1
  have hb := first_ae (κ := κ) hP.2
  let p := recProb alg P κ D a
  let E := fun s : A → A => agentExp alg P κ (fun μ _ I => payoff D s a μ I)
  have hi (s : A → A) := avg_int alg measurable_snd measurable_fst hb (payoff D s a)
    (fun I => by unfold payoff; fun_prop)
  have gainB (s : A → A) : E s - E id ≤ N := by
    let f := fun b => if b = a then s b else b
    have hi' := (hi s).sub (hi id)
    unfold E agentExp
    rw [← integral_sub (hi s) (hi id)]
    refine (Measure.integral_compProd hi').le.trans ?_
    unfold Measure.compProd at hi'
    refine (integral_mono_ae hi'.integral_compProd (integrable_const N) ?_).trans (by simp)
    filter_upwards [hP.2, h42] with μ hm hs
    obtain ⟨ν, hν, he⟩ := hκ.2 μ hm
    simp only [Kernel.prodMkLeft_apply, he, Pi.sub_apply]
    refine le_trans (le_of_eq ?_) (hbound μ hm hs ν hν f)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← mul_sub]
    unfold payoff
    rw [← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases e : I t = a <;> simp [f, e, mul_sub]
  have hN : 0 ≤ N := by simpa using gainB id
  have H : E σ - E id ≤ p := by
    refine (sub_le_self _ (show 0 ≤ E id from ?_)).trans ?_
    · apply integral_nonneg_of_ae
      filter_upwards [hb] with z hz
      exact Finset.sum_nonneg fun I _ => mul_nonneg (seq_nn alg _ _) (pay_bound hD id a hz I).1
    · refine integral_mono_ae (hi σ) (avg_int alg measurable_snd measurable_fst hb
        (fun _ => mass D a) (fun _ => continuous_const)) ?_
      filter_upwards [hb] with z hz
      exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (pay_bound hD σ a hz I).2 (seq_nn alg _ _)
  let x := E σ / p - E id / p
  have hx : x * p = E σ - E id := by
    unfold x
    rw [← sub_div, div_mul_cancel₀ _ (show p ≠ 0 from ne_of_gt hp)]
  have hxN : x * p ≤ N := hx.trans_le (gainB σ)
  have hx1 : x ≤ 1 := (mul_le_mul_iff_left₀ (show 0 < p from hp)).mp (by rw [one_mul, hx]; exact H)
  have hR0 : 0 ≤ R := by
    have hz := hR (fun _ _ => 0) (by intros; simp)
    simpa [expExtRegret, extRegret] using hz
  have hc : 0 ≤ c := by unfold c concTerm; positivity
  rw [sub_le_comm]
  change x ≤ _
  unfold epsMin
  have elim (y : WithTop ℝ) (h : (x : WithTop ℝ) ≤ y) : x ≤ y.untopD 1 := by
    cases y with
    | top => simpa using hx1
    | coe y => simpa using h
  apply elim
  refine le_min (le_min ?_ ?_) (by simpa using hx1)
  · rw [sub_sub]
    by_cases hd : 0 < d
    · exact ratio hp hN hxN hd (lemma_4_5 α Δ ρ hα hΔ P κ D hP hκ hD h41 h42 alg R hR hd a)
    · have he : ¬ 0 < α * (d - (R + c)) := not_lt.mpr
        (mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith))
      simp [etaVal, he]
  · exact ratio hp hN hxN hΔ (lemma_4_6 α Δ ρ hα hΔ P κ D hP hκ hD h41 h42 alg R hR a)

private lemma splitSeq (alg : BanditAlg A) (u : Fin (T+1) → A → ℝ) (F : (Fin (T+1) → A) → ℝ) :
    ∑ I, seqProb alg u I * F I =
      ∑ I : Fin T → A, seqProb alg (fun t => u t.castSucc) I *
        ∑ a, alg.prob T I (fun t => u t.castSucc (I t)) a * F (Fin.snoc I a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T+1) => A)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc]
  congr 1
  unfold seqProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    change alg.prob t (fun s => (Fin.snoc I a : Fin (T+1) → A) (Fin.castLE t.isLt.le s).castSucc)
      (fun s => u (Fin.castLE t.isLt.le s).castSucc ((Fin.snoc I a : Fin (T+1) → A) (Fin.castLE t.isLt.le s).castSucc))
      ((Fin.snoc I a : Fin (T+1) → A) t.castSucc) = _
    simp only [Fin.snoc_castSucc]
  · change alg.prob T (fun s => (Fin.snoc I a : Fin (T+1) → A) s.castSucc)
      (fun s => u s.castSucc ((Fin.snoc I a : Fin (T+1) → A) s.castSucc)) ((Fin.snoc I a : Fin (T+1) → A) (Fin.last T)) = _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma seq_sum (alg : BanditAlg A) (u : Fin T → A → ℝ) :
    ∑ I, seqProb alg u I = 1 := by
  induction T with
  | zero => simp [seqProb]
  | succ T ih =>
    simpa only [mul_one, alg.prob_sum_one, ih] using splitSeq alg u (fun _ => 1)

private lemma cube {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)}
    (h : IsRewardLaw μ ν) : ∀ᵐ u ∂Measure.pi (fun t => (ν t : Measure (A → ℝ))),
      ∀ t a, u t a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro t
  exact (Measure.tendsto_eval_ae_ae (μ := fun j => (ν j : Measure (A → ℝ))) (i := t)).eventually (h.1 t)

private lemma gain_le [DecidableEq A] [Nonempty A] {D : Fin T → ℝ} (hD : IsTemporalBelief D)
    {μ : Fin T → A → ℝ} {ν : Fin T → ProbabilityMeasure (A → ℝ)} (hν : IsRewardLaw μ ν)
    {alg : BanditAlg A} {R : ℝ} (hR : ExtRegretGuarantee alg D R) (a : A) :
    transcriptExp alg ν (fun _ I => ∑ t, D t * (μ t a - μ t (I t))) ≤ R := by
  refine (lemma_4_3 D hD μ ν hν alg (fun _ => a)).1.le.trans ?_
  have hi := avg_int alg measurable_id measurable_id (cube hν)
    (fun u I => ∑ t, D t * (u t a - u t (I t))) (fun _ => by fun_prop)
  refine (integral_mono_ae hi (integrable_const R) ?_).trans (by simp)
  filter_upwards [cube hν] with u hu
  refine le_trans ?_ (hR u hu)
  exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
    (Finset.le_sup' (f := fun b => ∑ t, D t * (u t b - u t (I t))) (Finset.mem_univ a)) (seq_nn alg _ _)

private lemma comparator [Nonempty A] (D : Fin T → ℝ) (μ : Fin T → A → ℝ) :
    ∃ a : A, ∀ I, pseudoRegret D μ I = ∑ t, D t * (μ t a - μ t (I t)) := by
  obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => ∑ t, D t * μ t a)
  refine ⟨a, fun I => le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (Finset.le_sup' (f := fun c => ∑ t, D t * (μ t c - μ t (I t))) (Finset.mem_univ a))⟩
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← h]
  gcongr
  exact Finset.le_sup' (f := fun c => ∑ t, D t * μ t c) (Finset.mem_univ b)

theorem solution {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (α Δ ρ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (P : Fin T → Measure (Fin T → A → ℝ)) (κ : Fin T → Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → Fin T → ℝ)
    (hP : ∀ i, IsRewardBelief (P i)) (hκ : ∀ i, IsRewardModel (κ i))
    (hD : ∀ i, IsTemporalBelief (D i))
    (h41 : ∀ i, Assumption41 (P i) (D i) α Δ) (h42 : ∀ i, Assumption42 (P i) ρ)
    (alg : BanditAlg A) (R : Fin T → ℝ) (hR : ∀ i, ExtRegretGuarantee alg (D i) (R i)) :
    ∀ i : Fin T, IsApproxICAgent alg (P i) (κ i) (D i)
      (epsExt (Fintype.card A) α Δ ρ (D i) (R i)) := by
  intro i
  unfold epsExt
  dsimp only
  rw [show Δ - 2 * ρ * phiD (D i) - R i - concTerm (Fintype.card A) (D i) =
    Δ - (R i + concTerm (Fintype.card A) (D i) + 2 * ρ * phiD (D i)) by ring]
  refine incentive (N := R i + 2 * ρ * phiD (D i) + concTerm (Fintype.card A) (D i))
    hα hΔ (hP i) (hκ i) (hD i) (h41 i) (h42 i) (hR i) ?_
  intro μ hm hs ν hν f
  obtain ⟨a, ha⟩ := comparator (D i) μ
  have bound := (lemma_4_4 ρ (D i) (hD i) (P i) (hP i) (h42 i)).1 μ hm hs
  let G := fun (g : A → A) (I : Fin T → A) => ∑ t, D i t * (μ t (g (I t)) - μ t (I t))
  let F := fun (g : A → A) (u : Fin T → A → ℝ) => ∑ I, seqProb alg u I * G g I
  let Q := Measure.pi fun t => (ν t : Measure (A → ℝ))
  let d := 2 * ρ * phiD (D i)
  have hi (g : A → A) : Integrable (F g) Q := avg_int alg measurable_id measurable_id (cube hν)
    (fun _ => G g) (fun _ => continuous_const)
  have hg : (∫ u, F (fun _ => a) u ∂Q) ≤ R i := gain_le (hD i) hν (hR i) a
  have hc : 0 ≤ concTerm (Fintype.card A) (D i) := by unfold concTerm; positivity
  change (∫ u, F f u ∂Q) ≤ R i + d + _
  calc
    _ ≤ ∫ u, F (fun _ => a) u + d ∂Q := by
      refine integral_mono (hi f) ((hi (fun _ => a)).add (integrable_const d)) ?_
      intro u
      simp only [Pi.add_apply]
      calc
        _ ≤ ∑ I, seqProb alg u I * (G (fun _ => a) I + d) := by
          refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left ?_ (seq_nn alg _ _)
          have h := bound I
          rw [ha I] at h
          exact (Finset.le_sup' (f := fun g : A → A => G g I) (Finset.mem_univ f)).trans h
        _ = _ := by simp only [F, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, seq_sum, one_mul]
    _ ≤ _ := by
      rw [integral_add (hi (fun _ => a)) (integrable_const d)]
      have he : (∫ _ : Fin T → A → ℝ, d ∂Q) = d := by simp [Q]
      rw [he]
      linarith
