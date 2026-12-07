-- Prove2me | Theorems.hex_2d.hex_58.Thm_GlobalTheory_LeviBlockExponent_modExp_position
-- name    : GlobalTheory.LeviBlockExponent.modExp_position
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:03.974795+00:00
-- url     : https://prove2.me/theorems/2d58cb32-3108-5422-9298-82fa3705bdc7
-- title:
--   Levi Block Exponent: mod Exp position
-- statement:
--   The Levi Block Exponent construction uses the mod Exp position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterAtBlockElement.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterAtBlockElement.lean#L9-L38

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtBlockElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviBlockExponent

theorem GlobalTheory.LeviBlockExponent.modExp_position (n i : ℕ) (h : i + 1 ≤ n) :
    modExp (fun j : Fin (i + 2) => Fin (blockSizes₂ n i j)) (⟨i, by omega⟩ : Fin (i + 2)) =
      ((n : ℤ) - i - 1) - i := by sorry
