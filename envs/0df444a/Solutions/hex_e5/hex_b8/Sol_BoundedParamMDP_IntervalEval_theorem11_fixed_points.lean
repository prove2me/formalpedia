-- Prove2me | solution 1 for BoundedParamMDP.IntervalEval.theorem11_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T16:30:38.201659+00:00
-- url     : https://prove2.me/submissions/5ddfb100-bc4b-46d5-9d68-26c7c0f2af4f

import Mathlib
import Definitions.hex_43.hex_9e.Def_BoundedParamMDP_Optimal_MDP
import Definitions.hex_63.hex_1f.Def_BoundedParamMDP_Optimal_BMDP
import Definitions.hex_32.hex_ad.Def_BoundedParamMDP_IntervalEval_IntervalPolicyEvaluation
import Theorems.hex_66.hex_e5.Thm_BoundedParamMDP_IntervalEval_interval_policy_evaluation_converges
import Theorems.hex_a4.hex_df.Thm_BoundedParamMDP_IntervalEval_theorem10_contraction
open BoundedParamMDP.IntervalEval

theorem solution {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]
    [Nonempty A] (B : BoundedParamMDP.Optimal.BMDP Q A) (π : BoundedParamMDP.Optimal.Policy Q A) :
    IVIlo B π (BoundedParamMDP.Optimal.lowerV B π) = BoundedParamMDP.Optimal.lowerV B π ∧
    IVIhi B π (BoundedParamMDP.Optimal.upperV B π) = BoundedParamMDP.Optimal.upperV B π ∧
    IVI B π (BoundedParamMDP.Optimal.lowerV B π, BoundedParamMDP.Optimal.upperV B π) =
      (BoundedParamMDP.Optimal.lowerV B π, BoundedParamMDP.Optimal.upperV B π) := by
  obtain ⟨clo, hclo0, hclo1, hclo⟩ := (theorem10_contraction B π).1
  obtain ⟨chi, hchi0, hchi1, hchi⟩ := (theorem10_contraction B π).2
  -- Lipschitz (hence continuous) lower operator
  have hlipLo : LipschitzWith ⟨clo, hclo0⟩ (IVIlo B π) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    exact hclo v u
  have hcontLo : Continuous (IVIlo B π) := hlipLo.continuous
  -- Lipschitz (hence continuous) upper operator
  have hlipHi : LipschitzWith ⟨chi, hchi0⟩ (IVIhi B π) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    exact hchi v u
  have hcontHi : Continuous (IVIhi B π) := hlipHi.continuous
  -- continuity of the interval operator on pairs
  have hcont : Continuous (IVI B π) := by
    change Continuous (fun V : (Q → ℝ) × (Q → ℝ) => (IVIlo B π V.1, IVIhi B π V.2))
    exact (hcontLo.comp continuous_fst).prodMk (hcontHi.comp continuous_snd)
  -- convergence of the iterates started at (0, 0)
  have hconv := interval_policy_evaluation_converges B π
    ((0 : Q → ℝ), (0 : Q → ℝ)) (le_refl (0 : Q → ℝ))
  -- the image of the iterates under IVI also converges to IVI applied to the limit
  have hT : Filter.Tendsto
      (fun n : ℕ => IVI B π ((IVI B π)^[n] ((0 : Q → ℝ), (0 : Q → ℝ)))) Filter.atTop
      (nhds (IVI B π (BoundedParamMDP.Optimal.lowerV B π,
        BoundedParamMDP.Optimal.upperV B π))) :=
    (hcont.tendsto _).comp hconv
  -- but that image sequence is just the shifted iterate sequence
  have hS : Filter.Tendsto
      (fun n : ℕ => IVI B π ((IVI B π)^[n] ((0 : Q → ℝ), (0 : Q → ℝ)))) Filter.atTop
      (nhds (BoundedParamMDP.Optimal.lowerV B π,
        BoundedParamMDP.Optimal.upperV B π)) := by
    have h := hconv.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.iterate_succ_apply', Function.comp_def] using h
  -- uniqueness of limits gives the fixed-point equation
  have hfix := tendsto_nhds_unique hT hS
  refine ⟨?_, ?_, hfix⟩
  · simpa only [IVI] using congrArg Prod.fst hfix
  · simpa only [IVI] using congrArg Prod.snd hfix
