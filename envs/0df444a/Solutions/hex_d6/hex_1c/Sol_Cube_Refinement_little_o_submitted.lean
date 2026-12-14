-- Prove2me | solution 1 for Cube.Refinement.little_o_submitted
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-14T18:08:15.489684+00:00
-- url     : https://prove2.me/submissions/7f5c4d57-e93d-4a78-b892-65acc99b1fa1

import Definitions.hex_fb.hex_6c.Def_DSubmissionCubeRefinement
import Mathlib.Tactic
set_option autoImplicit false
open Cube.Refinement Cube.Numerics Multiscale OAI.PowerSaving Filter Asymptotics

theorem solution :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp ((cubeUpper : ℝ) * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨planner, solve, W, hprog, hwork⟩ := exact_dft
  let t (n : ℕ) := Real.sqrt (Real.log (Real.log (n : ℝ)))
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hgap : Tendsto (fun n => ((cubeUpper : ℝ) - coef) * t n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr improves_fraction)).2 ht
  have he : (fun n => Real.exp (coef * t n)) =o[atTop]
      (fun n => Real.exp ((cubeUpper : ℝ) * t n)) :=
    Real.isLittleO_exp_comp_exp_comp.mpr (by simpa only [sub_mul] using hgap)
  exact ⟨planner, solve, W, hprog, hwork.trans_isLittleO
    ((isBigO_refl (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) atTop).mul_isLittleO he)⟩

