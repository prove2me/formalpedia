-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:56.615168+00:00
-- url     : https://prove2.me/submissions/1e81429d-b1cc-4778-b89b-467bf91fd595

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow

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
theorem _root_.solution {Y Z : HahnSeries ℚ Ω} (hY : LatS L Y) (hZ : LatS L Z) : LatS L (Y + Z) := by
  intro r hr
  by_cases h : Y.coeff r = 0
  · exact hZ r (by simpa [h] using hr)
  · exact hY r h
end GlobalTheory.PrimInv
