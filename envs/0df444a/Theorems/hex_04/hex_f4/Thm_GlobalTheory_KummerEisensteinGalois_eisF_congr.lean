-- Prove2me | Theorems.hex_04.hex_f4.Thm_GlobalTheory_KummerEisensteinGalois_eisF_congr
-- name    : GlobalTheory.KummerEisensteinGalois.eisF_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:13.478678+00:00
-- url     : https://prove2.me/theorems/04f4835c-1c4b-4ad7-952b-e9cc3972a347
-- title:
--   Kummer Eisenstein Galois: eis F congr
-- statement:
--   The Kummer Eisenstein Galois construction uses the eis F congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PsumGaloisUnitPiece.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PsumGaloisUnitPiece.lean#L23-L27

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_63.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZpowCongrOfModEq
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois

theorem GlobalTheory.KummerEisensteinGalois.eisF_congr {K : Type} [Field K] [CharZero K] (j M : ℕ) (ζ : K) (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (a₁ a₂ a₂' : ℤ) (h : a₂ ≡ a₂' [ZMOD M]) (n : ℕ) :
    eisF j M ζ a₁ a₂ n = eisF j M ζ a₁ a₂' n := by sorry
