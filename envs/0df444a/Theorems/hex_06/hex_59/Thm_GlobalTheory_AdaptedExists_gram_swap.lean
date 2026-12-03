-- Prove2me | Theorems.hex_06.hex_59.Thm_GlobalTheory_AdaptedExists_gram_swap
-- name    : GlobalTheory.AdaptedExists.gram_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:25:41.064428+00:00
-- url     : https://prove2.me/theorems/06592022-afda-58bc-af5c-6fcdfe41e8c1
-- title:
--   Adapted Exists: gram swap
-- statement:
--   The Adapted Exists construction uses the gram swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L38-L40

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
variable {E : Type} [Field E] [StarRing E] {n : ℕ}

theorem GlobalTheory.AdaptedExists.gram_swap {k l : Type} [Fintype k] [Fintype l] {J : Matrix (Fin n) (Fin n) E} (hJ : Jᴴ = J)
    (A : Matrix (Fin n) k E) (B : Matrix (Fin n) l E) : Bᴴ * J * A = (Aᴴ * J * B)ᴴ := by sorry
