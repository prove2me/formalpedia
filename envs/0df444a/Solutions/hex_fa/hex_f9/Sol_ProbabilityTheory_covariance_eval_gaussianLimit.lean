-- Prove2me | solution 1 for ProbabilityTheory.covariance_eval_gaussianLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:42:59.008292+00:00
-- url     : https://prove2.me/submissions/23010a21-f842-4ec0-a344-354d1e82305c

import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
import Theorems.hex_7a.hex_dd.Thm_ProbabilityTheory_covariance_eval_gaussianProjectiveFamily
import Theorems.hex_fe.hex_3a.Thm_ProbabilityTheory_hasLaw_restrict_gaussianLimit


  
                                                     
                                                                   
                     
  

open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]
theorem solution {s t : ℝ≥0} :
    cov[fun x ↦ x s, fun x ↦ x t; gaussianLimit] = min s t := by
  convert (hasLaw_restrict_gaussianLimit (I := {s, t})).covariance_fun_comp
    (f := Function.eval ⟨s, by simp⟩) (g := Function.eval ⟨t, by simp⟩) ?_ ?_
  · rfl
  · rfl
  · rw [covariance_eval_gaussianProjectiveFamily]
  all_goals exact Measurable.aemeasurable (by fun_prop)
