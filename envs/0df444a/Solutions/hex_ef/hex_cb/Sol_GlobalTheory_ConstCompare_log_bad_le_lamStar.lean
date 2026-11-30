-- Prove2me | solution 1 for GlobalTheory.ConstCompare.log_bad_le_lamStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:51.752784+00:00
-- url     : https://prove2.me/submissions/063ec5b9-9786-460b-8bb9-677ba66ab436

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_44.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_half_f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (D : D7) :
    Real.log (D.host.QS * (D.host.q : ℝ) * D.host.d * D.host.g 0 * D.host.g 1) ≤ WeightAlgebra.lamStar D := by
  have hq : (0 : ℝ) < D.host.q := by exact_mod_cast D.host.hyp.1.pos
  have hd : (0 : ℝ) < D.host.d := by exact_mod_cast D.host.hyp.2.1.pos
  have h0 : (0 : ℝ) < D.host.g 0 := by exact_mod_cast (D.host.g_prime 0).pos
  have h1 : (0 : ℝ) < D.host.g 1 := by exact_mod_cast (D.host.g_prime 1).pos
  have hn : (1 : ℝ) ≤ D.R.n := by
    exact_mod_cast D.R.ord_pos
  unfold WeightAlgebra.lamStar
  rw [DimensionConstantBounds.half_f, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by have := D.host.QS_pos; positivity) ?_
  have hQ : (0 : ℝ) < D.host.QS := by exact_mod_cast D.host.QS_pos
  have h2 : (D.host.QS : ℝ) ≤ 4 * (D.R.n : ℝ) ^ 2 := by
    have : (D.host.QS : ℝ) ≤ (D.R.n : ℝ) ^ 2 := by exact_mod_cast D.host.QS_le
    nlinarith
  have h3 : (0 : ℝ) ≤ (D.host.q : ℝ) * D.host.d * D.host.g 0 * D.host.g 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]
end GlobalTheory.ConstCompare
