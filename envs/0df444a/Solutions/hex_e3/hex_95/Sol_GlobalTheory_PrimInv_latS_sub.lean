-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:56.598342+00:00
-- url     : https://prove2.me/submissions/9e219fd8-9e25-416a-a8f2-780696733d04

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_PrimInv_latS_add
import Theorems.hex_5a.hex_8f.Thm_GlobalTheory_PrimInv_latS_neg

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
variable {L : ℕ}
namespace GlobalTheory.PrimInv
theorem _root_.solution {Y Z : HahnSeries ℚ Ω} (hY : LatS L Y) (hZ : LatS L Z) : LatS L (Y - Z) := by
  rw [sub_eq_add_neg]; exact latS_add hY (latS_neg hZ)
end GlobalTheory.PrimInv
