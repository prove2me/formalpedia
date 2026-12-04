-- Prove2me | solution 1 for SharedControl.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:51:35.960146+00:00
-- url     : https://prove2.me/submissions/abea1d03-0c9f-4f37-a9ce-4b3037301b5c

import Mathlib
import Definitions.hex_8a.hex_df.Def_SharedControl_Model
import Definitions.hex_b6.hex_27.Def_SharedControl_Standing
import Definitions.hex_f9.hex_3d.Def_SharedControl_Feasible
import Definitions.hex_a3.hex_41.Def_SharedControl_ts
import Definitions.hex_cc.hex_18.Def_SharedControl_rbar
import Definitions.hex_c6.hex_6e.Def_SharedControl_Ps
import Theorems.hex_3a.hex_89.Thm_SharedControl_ts_le_iff
import Theorems.hex_b4.hex_61.Thm_SharedControl_approval_prob_eq_one_iff

open MeasureTheory ProbabilityTheory SharedControl

private lemma integrable_bad_payoff_cond {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (hM : Standing M) (t : ℝ) (A : Set Ω) (hA_pos : 0 < M.P A) :
    Integrable (fun ω => -(M.πb - M.r ω + t)) (M.P[|A]) := by
  have := hM.isProbabilityMeasure
  have : IsProbabilityMeasure (M.P[|A]) := ProbabilityTheory.cond_isProbabilityMeasure hA_pos.ne'
  have hmeas : Measurable (fun ω => -(M.πb - M.r ω + t)) :=
    ((measurable_const.sub hM.measurable_r).add measurable_const).neg
  refine Integrable.of_bound hmeas.aestronglyMeasurable (|M.πb| + M.rh + |t|) ?_
  have hae : ∀ᵐ ω ∂(M.P[|A]), M.r ω ∈ Set.Icc M.rl M.rh := by
    rw [ProbabilityTheory.cond]
    exact Measure.ae_smul_measure (ae_restrict_of_ae hM.ae_mem_Icc) _
  filter_upwards [hae] with ω hω
  rw [Real.norm_eq_abs, abs_neg]
  have hr_nonneg : 0 ≤ M.r ω := le_trans hM.rl_nonneg hω.1
  have h1 : |M.πb - M.r ω + t| ≤ |M.πb - M.r ω| + |t| := abs_add_le _ _
  have h2 : |M.πb - M.r ω| ≤ |M.πb| + |M.r ω| := abs_sub _ _
  have h3 : |M.r ω| = M.r ω := abs_of_nonneg hr_nonneg
  linarith [hω.2]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    ((∀ (ω : Ω) (t : ℝ), ¬ (0 < M.πb + M.r ω - t ∧ 0 ≤ M.πb - M.r ω + t)) ∧
      ∀ (t : ℝ) (A : Set Ω), MeasurableSet A → 0 < M.P A →
        (∀ ω ∈ A, 0 < M.πb + M.r ω - t) →
        ∫ ω, (M.πb - M.r ω + t) ∂(M.P[|A]) < 0) ∧
    (Ps M = 1 ↔ rbar M - M.rl ≤ 2 * M.πg) := by
  have := hM.isProbabilityMeasure
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ω t ⟨h1, h2⟩
    linarith [hM.πb_nonpos]
  · intro t A hA hPA hpos
    let g : Ω → ℝ := fun ω => -(M.πb - M.r ω + t)
    have hg_pos_on : ∀ ω ∈ A, 0 < g ω := by
      intro ω hω
      dsimp only [g]
      linarith [hpos ω hω, hM.πb_nonpos]
    have hg_int : Integrable g (M.P[|A]) := integrable_bad_payoff_cond M hM t A hPA
    have hae_A : ∀ᵐ ω ∂(M.P[|A]), ω ∈ A := by
      rw [ProbabilityTheory.cond]
      exact Measure.ae_smul_measure (ae_restrict_mem hA) _
    have hg_nonneg : 0 ≤ᵐ[M.P[|A]] g := by
      filter_upwards [hae_A] with ω hω
      exact (hg_pos_on ω hω).le
    have hsupp : A ⊆ Function.support g := by
      intro ω hω
      exact (hg_pos_on ω hω).ne'
    have hcond_A : (M.P[|A]) A = 1 := ProbabilityTheory.cond_apply_self hPA.ne' (measure_ne_top M.P A)
    have hsupp_pos : 0 < (M.P[|A]) (Function.support g) := by
      calc (0 : ENNReal) < 1 := zero_lt_one
        _ = (M.P[|A]) A := hcond_A.symm
        _ ≤ (M.P[|A]) (Function.support g) := measure_mono hsupp
    have hg_int_pos : 0 < ∫ ω, g ω ∂(M.P[|A]) :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int).mpr hsupp_pos
    have hneg : ∫ ω, g ω ∂(M.P[|A]) = - ∫ ω, (M.πb - M.r ω + t) ∂(M.P[|A]) :=
      integral_neg _
    linarith
  · have hPs_eq : Ps M = 1 ↔ M.P {ω | ts M ≤ M.πg + M.r ω} = 1 := by
      rw [Ps, Measure.real_def]
      constructor
      · intro h
        exact (ENNReal.toReal_eq_one_iff _).mp h
      · intro h
        rw [h, ENNReal.toReal_one]
    rw [hPs_eq, approval_prob_eq_one_iff M hM (ts M), ts_le_iff M hM]
