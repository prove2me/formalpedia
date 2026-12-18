-- Prove2me | solution 1 for PriorAgnosticIC.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:30.298935+00:00
-- url     : https://prove2.me/submissions/5b039683-9d7d-445c-afb2-f4f1d0d8364a

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent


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

theorem solution {A : Type*} [Fintype A] [DecidableEq A] {T m : ℕ} (alg : BanditAlg A)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (hP : IsRewardBelief P) (hκ : IsRewardModel κ)
    (Dk : Fin m → Fin T → ℝ) (hDk : ∀ k, IsTemporalBelief (Dk k))
    (w : Fin m → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ε : ℝ)
    (hIC : ∀ k, IsApproxICAgent alg P κ (Dk k) ε) :
    IsApproxICAgent alg P κ (fun t => ∑ k, w k * Dk k t) ε := by
  intro σ a hp
  let _ := hP.1
  let _ := hκ.1
  have hb := first_ae (κ := κ) hP.2
  let E (F : (Fin T → A → ℝ) → (Fin T → A) → ℝ) := agentExp alg P κ (fun μ _ I => F μ I)
  let D := fun t => ∑ k, w k * Dk k t
  have lin (F : (Fin T → ℝ) → (Fin T → A → ℝ) → (Fin T → A) → ℝ)
      (hc : ∀ k I, Continuous fun x => F (Dk k) x I)
      (he : ∀ μ I, F D μ I = ∑ k, w k * F (Dk k) μ I) :
      E (F D) = ∑ k, w k * E (F (Dk k)) := by
    unfold E agentExp
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun k _ => (avg_int alg measurable_snd measurable_fst hb _ (hc k)).const_mul (w k))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun I _ => by ring
  have lpay (s : A → A) : E (payoff D s a) = ∑ k, w k * E (payoff (Dk k) s a) := by
    refine lin (fun d => payoff d s a) (fun _ I => by unfold payoff; fun_prop) ?_
    intro μ I
    simp only [payoff, D, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
  have lm : recProb alg P κ D a = ∑ k, w k * recProb alg P κ (Dk k) a := by
    refine lin (fun d _ => mass d a) (fun _ _ => continuous_const) ?_
    intro μ I
    simp only [mass, D, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
  have step (k : Fin m) : E (payoff (Dk k) σ a) - E (payoff (Dk k) id a) ≤
      ε * recProb alg P κ (Dk k) a := by
    by_cases hk : 0 < recProb alg P κ (Dk k) a
    · have h := hIC k σ a hk
      change E (payoff (Dk k) σ a) / recProb alg P κ (Dk k) a - ε ≤ E (payoff (Dk k) id a) / recProb alg P κ (Dk k) a at h
      apply (div_le_iff₀ hk).mp
      rw [sub_div]
      linarith
    have bound (s : A → A) : 0 ≤ E (payoff (Dk k) s a) ∧ E (payoff (Dk k) s a) ≤ recProb alg P κ (Dk k) a := by
      constructor
      · apply integral_nonneg_of_ae
        filter_upwards [hb] with p hm
        exact Finset.sum_nonneg fun I _ => mul_nonneg (seq_nn alg _ _) (pay_bound (hDk k) s a hm I).1
      · refine integral_mono_ae (avg_int alg measurable_snd measurable_fst hb (payoff (Dk k) s a)
          (fun I => by unfold payoff; fun_prop)) (avg_int alg measurable_snd measurable_fst hb
          (fun _ => mass (Dk k) a) (fun _ => continuous_const)) ?_
        filter_upwards [hb] with p hm
        exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (pay_bound (hDk k) s a hm I).2 (seq_nn alg _ _)
    have hz : recProb alg P κ (Dk k) a = 0 := le_antisymm (le_of_not_gt hk) ((bound σ).1.trans (bound σ).2)
    rw [hz, mul_zero]
    linarith [(bound σ).2, (bound id).1]
  change E (payoff D σ a) / recProb alg P κ D a - ε ≤ E (payoff D id a) / recProb alg P κ D a
  have h : E (payoff D σ a) - E (payoff D id a) ≤ ε * recProb alg P κ D a := by
    rw [lpay, lpay, lm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (step k) (hw0 k)
  have h' := (div_le_iff₀ hp).mpr h
  rw [sub_div] at h'
  linarith
