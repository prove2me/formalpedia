-- Prove2me | Theorems.hex_37.hex_14.Thm_GlobalTheory_AdaptedExists_hasSignature_complement
-- name    : GlobalTheory.AdaptedExists.hasSignature_complement
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:20:57.355703+00:00
-- url     : https://prove2.me/theorems/3714dcae-9a6c-5193-bb2d-fe65240cb80d
-- title:
--   Adapted Exists: has Signature complement
-- statement:
--   The Adapted Exists construction uses the has Signature complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L83-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L83-L125

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists

theorem GlobalTheory.AdaptedExists.hasSignature_complement : ∀ (n m p q : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (J : Matrix (Fin n) (Fin n) ℂ) (T T' : Matrix (Fin n) κ ℂ) (B : Matrix (Fin n) (Fin m) ℂ), Jᴴ = J → Formalism.UG.HasSignature J p q → n = m + 2 * Fintype.card κ → Tᴴ * J * T = 0 → T'ᴴ * J * T' = 0 → Tᴴ * J * T' = 1 → Tᴴ * J * B = 0 → T'ᴴ * J * B = 0 → (Bᴴ * J * B).det ≠ 0 → Formalism.UG.HasSignature (Bᴴ * J * B) (p - Fintype.card κ) (q - Fintype.card κ) := by sorry
