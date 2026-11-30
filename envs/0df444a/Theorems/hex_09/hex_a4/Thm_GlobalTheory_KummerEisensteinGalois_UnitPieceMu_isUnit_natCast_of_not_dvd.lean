-- Prove2me | Theorems.hex_09.hex_a4.Thm_GlobalTheory_KummerEisensteinGalois_UnitPieceMu_isUnit_natCast_of_not_dvd
-- name    : GlobalTheory.KummerEisensteinGalois.UnitPieceMu.isUnit_natCast_of_not_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:07:43.12072+00:00
-- url     : https://prove2.me/theorems/09a4d92a-fa4f-5173-8464-da097993a1ca
-- title:
--   Unit Piece Mu: is Unit nat Cast of not dvd
-- statement:
--   The Unit Piece Mu construction uses the is Unit nat Cast of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharacterEntrySumEisensteinProduct.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharacterEntrySumEisensteinProduct.lean#L16-L19

import Mathlib
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UnitPieceMu.isUnit_natCast_of_not_dvd (p m N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) : IsUnit (N : ZMod (p ^ m)) := by sorry
