-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.term_28_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T20:16:55.15753+00:00
-- url     : https://prove2.me/submissions/7a2ad310-f487-4280-a02f-4a63977687b3

import Mathlib
import Definitions.hex_31.hex_d0.Def_OffPolicyDRL_CrossFit_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem q_measurable_bounded {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    Measurable M.q ∧ ∃ B : ℝ, ∀ x, ‖M.q x‖ ≤ B := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hFm (k : ℕ) : Measurable (F k) := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    exact measurable_const.mul
      ((mean_measurable M hM).stronglyMeasurable.integral_kernel (κ := K k)).measurable
  constructor
  · change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  · refine ⟨∑' k, B k, ?_⟩
    intro x
    have hF (k : ℕ) : ‖F k x‖ ≤ B k := by
      letI : IsMarkovKernel (K k) := step_markov M hM k
      have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
        norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
      dsimp only [F, B]
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
    have hB : Summable B :=
      (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hsum : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem target_policy_domination {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cη : ℝ) (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    M.ν0b ⊗ₘ M.πe ≤ ENNReal.ofReal Cη • (M.ν0b ⊗ₘ M.πb) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun p : S × A => d p.1 p.2) :=
    Kernel.measurable_rnDeriv M.πe M.πb
  have hdensity : M.πb.withDensity d = M.πe :=
    Kernel.ext (fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s))
  letI : IsMarkovKernel (M.πb.withDensity d) := hdensity ▸ hM.markov_πe
  have hne : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≠ ∞ := by
    have hset : MeasurableSet {x : S × A | d x.1 x.2 ≠ ∞} :=
      (hd (measurableSet_singleton (∞ : ℝ≥0∞))).compl
    apply (Measure.ae_compProd_iff hset).2
    exact Eventually.of_forall fun s => Kernel.rnDeriv_ne_top M.πe M.πb (a := s)
  have hdom : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≤ ENNReal.ofReal Cη := by
    filter_upwards [hne, hη] with x hx hbound
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal hbound
  rw [← hdensity, Measure.compProd_withDensity hd, ← withDensity_const]
  exact withDensity_mono hdom

private theorem accepted_jensen {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (CS' Cη : ℝ) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (qh : S × A → ℝ) (hqh : Measurable qh) (hqhb : ∃ C : ℝ, ∀ x, |qh x| ≤ C) :
    √(∫ o, (M.vOf' qh o.2.2.2 - M.v o.2.2.2) ^ 2 ∂M.obsLaw) ≤
      √(CS' * Cη) * M.normSA (fun x => qh x - M.q x) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let g (x : S × A) := qh x - M.q x
  let vdiff (s : S) := ∫ a, g (s, a) ∂M.πe s
  let next (o : S × A × ℝ × S) := o.2.2.2
  obtain ⟨hqm, B, hB⟩ := q_measurable_bounded M hM
  obtain ⟨C, hC⟩ := hqhb
  have hgm : Measurable g := hqh.sub hqm
  have hgn (x) : ‖g x‖ ≤ C + B := by
    exact (norm_sub_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hC x) (hB x))
  have hsqn (x) : ‖g x ^ 2‖ ≤ (C + B) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgn x) _
  have hvd (s) : vdiff s = M.vOf' qh s - M.v s := by
    have hfirst : Integrable (fun a : A => qh (s,a)) (M.πe s) :=
      integ_bounded (hqh.comp measurable_prodMk_left)
        (fun a => by simpa [Real.norm_eq_abs] using hC (s,a))
    have hsecond : Integrable (fun a : A => M.q (s,a)) (M.πe s) :=
      integ_bounded (hqm.comp measurable_prodMk_left) (fun a => hB (s,a))
    exact integral_sub hfirst hsecond
  have hvdm : Measurable vdiff :=
    (hgm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable
  have hvdn (s) : ‖vdiff s‖ ≤ C + B :=
    norm_integ_bounded (Eventually.of_forall fun a => hgn (s,a))
  have hsvd : Integrable (fun s => vdiff s ^ 2) M.ν0b := by
    apply integ_bounded (hvdm.pow_const 2) (C := (C + B) ^ 2)
    intro s
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvdn s) _
  have hse : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πe) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hsb : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πb) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hpoint (s) : vdiff s ^ 2 ≤ ∫ a, g (s,a) ^ 2 ∂M.πe s := by
    have hgs : Measurable (fun a => g (s,a)) := hgm.comp measurable_prodMk_left
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      (show Even (2 : ℕ) by decide).convexOn_pow
    exact hconv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (integ_bounded hgs (fun a => hgn (s,a)))
      (integ_bounded (hgs.pow_const 2) (fun a => hsqn (s,a)))
  have hstep : (∫ s, vdiff s ^ 2 ∂M.ν0b) ≤ ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe) := by
    rw [Measure.integral_compProd hse]
    exact integral_mono hsvd (hse.integral_compProd) hpoint
  have hηstep : (∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe)) ≤
      Cη * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    have h := integral_mono_measure (target_policy_domination M hM Cη hη)
      (Eventually.of_forall fun x : S × A => sq_nonneg (g x))
      (hsb.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCη.le, smul_eq_mul] using h
  have hmnext : Measurable next := by fun_prop
  have hmap :
      (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) = ∫ s, vdiff s ^ 2 ∂(M.obsLaw.map next) :=
    (integral_map hmnext.aemeasurable (hvdm.pow_const 2).aestronglyMeasurable).symm
  have hCSstep : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤ CS' * ∫ s, vdiff s ^ 2 ∂M.ν0b := by
    rw [hmap]
    have h := integral_mono_measure hS'
      (Eventually.of_forall fun s => sq_nonneg (vdiff s))
      (hsvd.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCS'.le, smul_eq_mul] using h
  have hfin : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
      (CS' * Cη) * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    rw [mul_assoc]
    exact hCSstep.trans (mul_le_mul_of_nonneg_left (hstep.trans hηstep) hCS'.le)
  simp only [← hvd]
  change √(∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
    √(CS' * Cη) * √(∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb))
  simpa only [Real.sqrt_mul (mul_nonneg hCS'.le hCη.le)] using Real.sqrt_le_sqrt hfin

private theorem q_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hmean (y : S × A) : 0 ≤ M.toMDP.meanReward y := by
    apply integral_nonneg_of_ae
    have hr : ∀ᵐ r ∂M.Rw y, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem y
    exact hr.mono fun _ h => h.1
  have hF (k : ℕ) : ‖F k‖ ≤ B k := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
      norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
  have hB : Summable B :=
    (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hsum : Summable (fun k => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
  have hlim : ∑' k, B k = M.Rmax / (1 - M.γ) := by
    dsimp only [B]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one, div_eq_mul_inv, mul_comm]
  change 0 ≤ (∑' k, F k) ∧ (∑' k, F k) ≤ _
  constructor
  · apply tsum_nonneg
    exact fun k => mul_nonneg (pow_nonneg hM.γ_nonneg _) (integral_nonneg hmean)
  · rw [← hlim]
    exact (le_abs_self _).trans <|
      (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem eval_values {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (q' : S × A → ℝ) (hq' : Measurable q')
    {B : ℝ} (hB : ∀ x, 0 ≤ q' x ∧ q' x ≤ B) :
    Measurable (M.vOf' q') ∧ ∀ s, 0 ≤ M.vOf' q' s ∧ M.vOf' q' s ≤ B := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  refine ⟨(hq'.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change 0 ≤ (∫ a, q' (s,a) ∂M.πe s) ∧ (∫ a, q' (s,a) ∂M.πe s) ≤ B
  refine ⟨integral_nonneg (fun a => (hB (s,a)).1), ?_⟩
  have hnorm : ∀ a, ‖q' (s,a)‖ ≤ B := fun a =>
    by simpa [Real.norm_of_nonneg (hB (s,a)).1] using (hB (s,a)).2
  exact (le_abs_self _).trans (norm_integ_bounded (Eventually.of_forall hnorm))

private theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

private theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb

private theorem obs_prob {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private theorem obs_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    ∀ᵐ o ∂M.obsLaw, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let μ : Measure ((S × A) × ℝ × S) := (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)
  let pack (p : (S × A) × ℝ × S) : S × A × ℝ × S := (p.1.1, p.1.2, p.2.1, p.2.2)
  have hp : Measurable pack := by dsimp only [pack]; fun_prop
  change ∀ᵐ o ∂μ.map pack, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff hp.aemeasurable (measurableSet_Icc.preimage (by fun_prop))).2
  change ∀ᵐ p ∂(M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P), p.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
  refine Eventually.of_forall fun x => ?_
  change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

private theorem square_add_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
  have hf₂ : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hg₂ : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hcross : (∫ x, f x * g x ∂μ) ≤
      √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have hp : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
    refine (integral_mono hfg hp
      (fun x => by rw [← norm_mul, Real.norm_eq_abs]; exact le_abs_self _)).trans ?_
    simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hholder
  have hf_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hg_nonneg : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hex : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
    funext x
    ring
  have hmul : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hpart : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf₂.add hmul
  rw [hex, integral_add hpart hg₂, integral_add hf₂ hmul,
    integral_const_mul, add_sq, Real.sq_sqrt hf_nonneg, Real.sq_sqrt hg_nonneg]
  linarith

private theorem square_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Integrable (fun x => g x ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ c ^ 2 * (∫ x, g x ^ 2 ∂μ) := by
  have hpow : ∀ᵐ x ∂μ, f x ^ 2 ≤ c ^ 2 * g x ^ 2 := by
    filter_upwards [hp] with x hx
    have hh := pow_le_pow_left₀ (norm_nonneg (f x)) hx 2
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using hh
  have hright : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg.const_mul _
  have hleft : Integrable (fun x => f x ^ 2) μ := by
    refine hright.mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpow] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hi := integral_mono_ae hleft hright hpow
  rw [integral_const_mul] at hi
  exact ⟨hleft, hi⟩

theorem _root_.solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    variance (fun o => M.ψ wh qh o - M.ψ M.w M.q o) M.obsLaw ≤
      2 * (Cη * M.Rmax / (1 - M.γ)) ^ 2 * M.normS (fun s => wh s - M.w s) ^ 2 +
        2 * (Cw * Cη * (1 + M.γ * √(CS' * Cη))) ^ 2 *
          M.normSA (fun x => qh x - M.q x) ^ 2 := by
  letI : IsProbabilityMeasure M.obsLaw := obs_prob M hM
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  let O := S × A × ℝ × S
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  have hBR : B * (1 - M.γ) = M.Rmax :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hM.γ_lt_one.ne')
  let sa (o : O) : S × A := (o.1, o.2.1)
  let sr (o : O) : ℝ := o.2.2.1
  let sn (o : O) : S := o.2.2.2
  let η (o : O) : ℝ := M.η (sa o).1 (sa o).2
  let ew (s : S) := wh s - M.w s
  let eq (x : S × A) := qh x - M.q x
  let ev (s : S) := M.vOf' qh s - M.v s
  let W (o : O) := ew o.1
  let Q (o : O) := -(eq (sa o))
  let V (o : O) := ev (sn o)
  let T (o : O) := sr o + M.γ * M.v (sn o) - M.q (sa o)
  let D₁ (o : O) := W o * η o * T o
  let D₂ (o : O) := wh o.1 * η o * (Q o + M.γ * V o)
  let sqInt (f : O → ℝ) : ℝ := ∫ o, f o ^ 2 ∂M.obsLaw
  obtain ⟨hqm, _, _⟩ := q_measurable_bounded M hM
  have hv : Measurable M.v ∧ ∀ s, 0 ≤ M.v s ∧ M.v s ≤ B :=
    eval_values M hM M.q hqm (q_interval M hM)
  obtain ⟨hvm, hvb⟩ := hv
  obtain ⟨hvhm, hvhb⟩ := eval_values M hM qh hqh hqhb
  have hwmeas : Measurable M.w :=
    (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have hewm : Measurable ew := hwh.sub hwmeas
  have heqm : Measurable eq := hqh.sub hqm
  have hsa : Measurable sa := by dsimp only [sa]; fun_prop
  have hsr : Measurable sr := by dsimp only [sr]; fun_prop
  have hsn : Measurable sn := by dsimp only [sn]; fun_prop
  have hEm : Measurable η :=
    (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp hsa
  have hηO : ∀ᵐ o ∂M.obsLaw, η o ≤ Cη := by
    have hh : ∀ᵐ x ∂M.obsLaw.map sa, M.η x.1 x.2 ≤ Cη := by
      rw [obs_state_action M hM]
      exact hη
    exact ae_of_ae_map hsa.aemeasurable hh
  have hwO : ∀ᵐ o : O ∂M.obsLaw, M.w o.1 ≤ Cw := by
    have hh : ∀ᵐ s ∂M.obsLaw.map Prod.fst, M.w s ≤ Cw := by
      rw [obs_state M hM]
      exact hw
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  have hWm : Measurable W := hewm.comp measurable_fst
  have hQm : Measurable Q := (heqm.comp hsa).neg
  have hVm : Measurable V := (hvhm.sub hvm).comp hsn
  have hTm : Measurable T := (hsr.add (measurable_const.mul (hvm.comp hsn))).sub (hqm.comp hsa)
  have hD₁m : Measurable D₁ := (hWm.mul hEm).mul hTm
  have hD₂m : Measurable D₂ :=
    ((hwh.comp measurable_fst).mul hEm).mul (hQm.add (measurable_const.mul hVm))
  have hW : MemLp W 2 M.obsLaw := MemLp.of_bound hWm.aestronglyMeasurable Cw (by
    filter_upwards [hwO] with o ho
    change ‖wh o.1 - M.w o.1‖ ≤ Cw
    rw [Real.norm_eq_abs]
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith [(hwhb o.1).1], by linarith [(hwhb o.1).2]⟩)
  have hQ : MemLp Q 2 M.obsLaw := MemLp.of_bound hQm.aestronglyMeasurable B (by
    refine Eventually.of_forall fun o => ?_
    change ‖-(qh (sa o) - M.q (sa o))‖ ≤ B
    rw [norm_neg, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hqhb (sa o)).1, (q_interval M hM (sa o)).2],
      by linarith [(hqhb (sa o)).2, (q_interval M hM (sa o)).1]⟩)
  have hV : MemLp V 2 M.obsLaw := MemLp.of_bound hVm.aestronglyMeasurable B (by
    refine Eventually.of_forall fun o => ?_
    change ‖M.vOf' qh (sn o) - M.v (sn o)‖ ≤ B
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hvhb (sn o)).1, (hvb (sn o)).2],
      by linarith [(hvhb (sn o)).2, (hvb (sn o)).1]⟩)
  have hTD : ∀ᵐ o ∂M.obsLaw, ‖T o‖ ≤ B := by
    filter_upwards [obs_reward M hM] with o hr
    have hmul := mul_le_mul_of_nonneg_left (hvb (sn o)).2 hM.γ_nonneg
    have hmul0 := mul_nonneg hM.γ_nonneg (hvb (sn o)).1
    change sr o ∈ Set.Icc (0 : ℝ) M.Rmax at hr
    change ‖sr o + M.γ * M.v (sn o) - M.q (sa o)‖ ≤ B
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨by linarith [hr.1, (q_interval M hM (sa o)).2], ?_⟩
    nlinarith [hr.2, (q_interval M hM (sa o)).1]
  have hηpos (o : O) : 0 ≤ η o := ENNReal.toReal_nonneg
  have h₁pt : ∀ᵐ o ∂M.obsLaw, ‖D₁ o‖ ≤ (Cη * B) * ‖W o‖ := by
    filter_upwards [hηO, hTD] with o he ht
    dsimp only [D₁]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hηpos o)]
    calc
      _ = (η o * ‖T o‖) * ‖W o‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul he ht (norm_nonneg _) hCη.le) (norm_nonneg _)
  let Z (o : O) := Q o + M.γ * V o
  have hZ : MemLp Z 2 M.obsLaw := hQ.add (hV.const_mul M.γ)
  have h₂pt : ∀ᵐ o ∂M.obsLaw, ‖D₂ o‖ ≤ (Cw * Cη) * ‖Z o‖ := by
    filter_upwards [hηO] with o ho
    change ‖(wh o.1 * η o) * Z o‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hwhb o.1).1, Real.norm_of_nonneg (hηpos o)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hwhb o.1).2 ho (hηpos o) hCw.le) (norm_nonneg _)
  obtain ⟨hD₁i, h₁⟩ := square_domination hD₁m hW.integrable_sq (mul_nonneg hCη.le hB) h₁pt
  obtain ⟨hD₂i, h₂⟩ := square_domination hD₂m hZ.integrable_sq (mul_nonneg hCw.le hCη.le) h₂pt
  have heW : sqInt W = M.normS ew ^ 2 := by
    change (∫ o : O, ew o.1 ^ 2 ∂M.obsLaw) = _
    rw [← integral_map measurable_fst.aemeasurable (hewm.pow_const 2).aestronglyMeasurable,
      obs_state M hM, Model.normS, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hQroot : √(sqInt Q) = M.normSA eq := by
    change √(∫ o, (-(eq (sa o))) ^ 2 ∂M.obsLaw) = _
    simp only [neg_sq]
    rw [← integral_map hsa.aemeasurable (heqm.pow_const 2).aestronglyMeasurable,
      obs_state_action M hM]
    rfl
  have hVroot : √(sqInt V) ≤ √(CS' * Cη) * M.normSA eq :=
    accepted_jensen M hM CS' Cη hCS' hCη hS' hη qh hqh
      ⟨B, fun x => by rw [abs_of_nonneg (hqhb x).1]; exact (hqhb x).2⟩
  have hVscaled : √(sqInt (fun o => M.γ * V o)) = M.γ * √(sqInt V) := by
    simp only [sqInt, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg M.γ),
      Real.sqrt_sq hM.γ_nonneg]
  have hqnorm : 0 ≤ M.normSA eq := Real.sqrt_nonneg _
  have hZbound : sqInt Z ≤ ((1 + M.γ * √(CS' * Cη)) * M.normSA eq) ^ 2 := by
    refine (square_add_integral hQ (hV.const_mul M.γ)).trans ?_
    change (√(sqInt Q) + √(sqInt (fun o => M.γ * V o))) ^ 2 ≤ _
    rw [hQroot, hVscaled]
    apply pow_le_pow_left₀ (add_nonneg hqnorm (mul_nonneg hM.γ_nonneg (Real.sqrt_nonneg _)))
    calc
      _ ≤ M.normSA eq + M.γ * (√(CS' * Cη) * M.normSA eq) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hVroot hM.γ_nonneg) _
      _ = _ := by ring
  let shift := (1 - M.γ) * ((∫ s, M.vOf' qh s ∂M.ν0e) - ∫ s, M.v s ∂M.ν0e)
  have he :
      (fun o => M.ψ wh qh o - M.ψ M.w M.q o) = fun o => (D₁ o + D₂ o) + shift := by
    funext o
    unfold Model.ψ
    dsimp only [D₁, D₂, W, Q, V, T, η, ew, eq, ev, shift, sa, sr, sn]
    have hval : M.vOf' M.q = M.v := rfl
    rw [hval]
    ring
  have hsumMeas : AEStronglyMeasurable (fun o => D₁ o + D₂ o) M.obsLaw :=
    (hD₁m.add hD₂m).aestronglyMeasurable
  rw [he, variance_add_const hsumMeas shift]
  have hpoint (o : O) : (D₁ o + D₂ o) ^ 2 ≤ 2 * D₁ o ^ 2 + 2 * D₂ o ^ 2 := by
    nlinarith [sq_nonneg (D₁ o - D₂ o)]
  have hmajor : Integrable (fun o => 2 * D₁ o ^ 2 + 2 * D₂ o ^ 2) M.obsLaw :=
    (hD₁i.const_mul 2).add (hD₂i.const_mul 2)
  have hminor : Integrable (fun o => (D₁ o + D₂ o) ^ 2) M.obsLaw :=
    hmajor.mono' ((hD₁m.add hD₂m).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun o => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint o)
  have hsum := integral_mono hminor hmajor hpoint
  have hleft : Integrable (fun o => 2 * D₁ o ^ 2) M.obsLaw := hD₁i.const_mul 2
  have hright : Integrable (fun o => 2 * D₂ o ^ 2) M.obsLaw := hD₂i.const_mul 2
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul] at hsum
  refine (variance_le_expectation_sq hsumMeas).trans (hsum.trans ?_)
  have h₁' : sqInt D₁ ≤ (Cη * B) ^ 2 * sqInt W := h₁
  have h₂' : sqInt D₂ ≤ (Cw * Cη) ^ 2 * sqInt Z := h₂
  change 2 * sqInt D₁ + 2 * sqInt D₂ ≤ _
  rw [heW] at h₁'
  calc
    _ ≤ 2 * ((Cη * B) ^ 2 * M.normS ew ^ 2) +
        2 * ((Cw * Cη) ^ 2 * (((1 + M.γ * √(CS' * Cη)) * M.normSA eq) ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁' (by norm_num)) (mul_le_mul_of_nonneg_left
        (h₂'.trans (mul_le_mul_of_nonneg_left hZbound (sq_nonneg _))) (by norm_num))
    _ = _ := by simp only [B, ew, eq, mul_div_assoc, mul_pow]; ring

end OffPolicyDRL.CrossFit
