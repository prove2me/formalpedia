-- Prove2me | Theorems.hex_23.hex_48.Thm_GlobalTheory_GoodIdemFlip_comp_flipAt_mem
-- name    : GlobalTheory.GoodIdemFlip.comp_flipAt_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:51:37.064917+00:00
-- url     : https://prove2.me/theorems/23489b27-b09e-50f2-86df-9a2564f7261d
-- title:
--   Good Idem Flip: comp flip At mem
-- statement:
--   The Good Idem Flip construction uses the comp flip At mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodIdempotentCoefficientConjugate.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodIdempotentCoefficientConjugate.lean#L115-L121

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdempotentCoefficientConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
open GlobalTheory GlobalTheory.GoodIdemFlip
variable {R : Ranks} {H : Host R} {K : Type} [Field K]

theorem GlobalTheory.GoodIdemFlip.comp_flipAt_mem (om : ∀ i : Fin 2, (ZMod (H.g i))ˣ →* Kˣ) (S : Set (Sq H)) {τ : LevelGroup H → K}
    (hτ : τ ∈ goodTypes om) : τ ∘ flipAt S ∈ goodTypes om := by sorry
