-- Prove2me | solution 1 for GlobalTheory.ConstCompare.G_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:08:47.132939+00:00
-- url     : https://prove2.me/submissions/46201cce-f14c-4eb4-9537-29debca2ede0

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_d6.hex_b7.Thm_GlobalTheory_ConstCompare_log_rd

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
theorem _root_.solution (L : SizeData₂ D) (X : WeightFamilies.Prov D) (PLam : ℝ) (po : ℕ) :
    WeightAlgebra.Gc L X PLam po = DimensionConstantBounds.G L X PLam po := by
  unfold WeightAlgebra.Gc DimensionConstantBounds.G DimensionConstantBounds.GOf DimensionConstantBounds.fieldSize DimensionConstantBounds.LamPlus
  rw [log_rd, log_rd]; rfl
end GlobalTheory.ConstCompare
