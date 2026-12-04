-- Prove2me | Theorems.hex_04.hex_06.Thm_GlobalTheory_GLq_SuppCusp_hcL_append
-- name    : GlobalTheory.GLq.SuppCusp.hcL_append
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:44:26.612162+00:00
-- url     : https://prove2.me/theorems/0406a6f0-8742-4029-87e6-9ddd24745d62
-- title:
--   Supp Cusp: hc L append
-- statement:
--   The Supp Cusp construction uses the hc L append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalListHarishChandraPairingNeZero.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalListHarishChandraPairingNeZero.lean#L103-L122

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_a8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionExteriorProductAssocCommStatement
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecompStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.SuppCusp
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.SuppCusp.hcL_append (L₁ L₂ : List (Pc g)) (h : ∀ p ∈ L₁ ++ L₂, IsChar p.2) (n : ℕ)
    (hn : n = degL L₁ + degL L₂) :
    hcL (L₁ ++ L₂) n = hc (degL L₁) (degL L₂) (hcL L₁ (degL L₁)) (hcL L₂ (degL L₂)) n := by sorry
