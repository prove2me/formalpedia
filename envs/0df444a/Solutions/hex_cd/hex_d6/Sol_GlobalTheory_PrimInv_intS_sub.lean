-- Prove2me | solution 1 for GlobalTheory.PrimInv.intS_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:06.491881+00:00
-- url     : https://prove2.me/submissions/64ea5ea0-67c2-4b6a-b578-fa2df43ac3c1

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_81.hex_a2.Thm_GlobalTheory_PrimInv_intS_add
import Theorems.hex_38.hex_1c.Thm_GlobalTheory_PrimInv_intS_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {A : ValuationSubring Ω}
namespace GlobalTheory.PrimInv
theorem _root_.solution {Y Z : HahnSeries ℚ Ω} (hY : IntS A Y) (hZ : IntS A Z) : IntS A (Y - Z) := by
  rw [sub_eq_add_neg]; exact intS_add hY (intS_neg hZ)
end GlobalTheory.PrimInv
