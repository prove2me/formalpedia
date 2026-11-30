-- Prove2me | Theorems.hex_31.hex_da.Thm_GlobalTheory_GLm_ProdChar_exists_prod_of_isIrr
-- name    : GlobalTheory.GLm.ProdChar.exists_prod_of_isIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:38:38.1582+00:00
-- url     : https://prove2.me/theorems/31da34e8-45df-538f-8fc5-e8bd5729d2fd
-- title:
--   Prod Char: exists prod of is Irr
-- statement:
--   The Prod Char construction uses the exists prod of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsListProd.lean#L52-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsListProd.lean#L52-L83

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMulStatement
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ProdChar

theorem GlobalTheory.GLm.ProdChar.exists_prod_of_isIrr {G₁ G₂ : Type} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    {ρ : G₁ × G₂ → ℂ} (hρ : IsIrr ρ) :
    ∃ p : (G₁ → ℂ) × (G₂ → ℂ), (IsIrr p.1 ∧ IsIrr p.2) ∧ ρ = fun z => p.1 z.1 * p.2 z.2 := by sorry
