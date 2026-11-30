-- Prove2me | Theorems.hex_47.hex_4e.Thm_GlobalTheory_CellRF_isSmooth_rhoM
-- name    : GlobalTheory.CellRF.isSmooth_rhoM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:42:50.582018+00:00
-- url     : https://prove2.me/theorems/474e928a-419b-58aa-8195-8828374e87e6
-- title:
--   Cell RF: is Smooth rho M
-- statement:
--   The Cell RF construction uses the is Smooth rho M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetPairFiltrationSwapLeft.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetPairFiltrationSwapLeft.lean#L51-L57

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_a8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorRepEquivNonzero
import Definitions.hex_16.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarActionStatement
import Definitions.hex_3b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapLeft
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellRF

theorem GlobalTheory.CellRF.isSmooth_rhoM {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {χ₁ χ₂ : kˣ →* ℂˣ} (h₁ : IsSmoothChar χ₁) (h₂ : IsSmoothChar χ₂) (u v : ℕ) :
    IsSmooth ((extTensor (detRep (Fin u) χ₁) (detRep (Fin v) χ₂)).comp
          (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom) := by sorry
