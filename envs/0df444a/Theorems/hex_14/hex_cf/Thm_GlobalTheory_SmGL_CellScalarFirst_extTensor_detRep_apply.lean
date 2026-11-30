-- Prove2me | Theorems.hex_14.hex_cf.Thm_GlobalTheory_SmGL_CellScalarFirst_extTensor_detRep_apply
-- name    : GlobalTheory.SmGL.CellScalarFirst.extTensor_detRep_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:59:47.736267+00:00
-- url     : https://prove2.me/theorems/14cf916b-0a94-57c7-b1db-f3e451040cbe
-- title:
--   Cell Scalar First: ext Tensor det Rep apply
-- statement:
--   The Cell Scalar First construction uses the ext Tensor det Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarFirst.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarFirst.lean#L17-L30

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.CellScalarFirst
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.CellScalarFirst.extTensor_detRep_apply (u v : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ) (g1 : GL (Fin u) k)
    (g2 : GL (Fin (v + 1)) k) (y : ℂ ⊗[ℂ] ℂ) :
    extTensor (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂) (g1, g2) y =
      ((χ₁ (GeneralLinearGroup.det g1) * χ₂ (GeneralLinearGroup.det g2) : ℂˣ) : ℂ) • y := by sorry
