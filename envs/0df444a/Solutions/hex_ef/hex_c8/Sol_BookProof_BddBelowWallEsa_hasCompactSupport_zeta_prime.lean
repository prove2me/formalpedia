-- Prove2me | solution 1 for BookProof.BddBelowWallEsa.hasCompactSupport_zeta_prime
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-22T04:04:18.677606+00:00
-- url     : https://prove2.me/submissions/0cbbb17a-11b4-4862-8bb4-1a0eebdc9917

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Definitions.hex_b8.hex_3e.Def_ChapterWeakSecondDerivative
import Mathlib
import Definitions.hex_36.hex_c3.Def_ChapterBddBelowWallEsa
open BookProof.BddBelowWallEsa



open MeasureTheory Metric Filter Topology Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction BookProof.WeakSecondDeriv

noncomputable section

theorem solution {r : ℝ} (hr : 0 < r) : HasCompactSupport (zeta' r) := by
  have h := hasCompactSupport_bumpG'.comp_smul (inv_ne_zero hr.ne')
  have h2 := h.mul_right (f' := fun _ : ℝ => r⁻¹)
  convert h2 using 1 <;> first | rfl | (funext x; simp only [zeta', Pi.mul_apply, smul_eq_mul, div_eq_mul_inv]; ring)
