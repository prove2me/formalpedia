-- Prove2me | solution 1 for GlobalTheory.ConstCompare.c_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:06:32.836676+00:00
-- url     : https://prove2.me/submissions/88e38d96-5b36-480f-8490-236e9c7d06e2

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_66.hex_fe.Thm_GlobalTheory_ConstCompare_c_eq_cOf
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_PP_eq_PPv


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
theorem _root_.solution (L : SizeData₂ D) {j : ℕ} (CP : ℝ) (w : WeightFamilies.Wt D j) :
    WeightAlgebra.cc D L CP 12 7 w = DimensionConstantBounds.c L CP (DimensionConstantBounds.degF w) := by
  rw [c_eq_cOf]; unfold DimensionConstantBounds.c; rw [DimensionConstantBounds.PP_eq_PPv]
end GlobalTheory.ConstCompare
