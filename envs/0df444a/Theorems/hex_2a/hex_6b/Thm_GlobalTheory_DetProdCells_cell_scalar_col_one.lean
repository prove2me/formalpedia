-- Prove2me | Theorems.hex_2a.hex_6b.Thm_GlobalTheory_DetProdCells_cell_scalar_col_one
-- name    : GlobalTheory.DetProdCells.cell_scalar_col_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:42.434828+00:00
-- url     : https://prove2.me/theorems/2a6bad6f-c5df-5511-9979-b8de4a09d66e
-- title:
--   Det Prod Cells: cell scalar col one
-- statement:
--   The Det Prod Cells construction uses the cell scalar col one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondCellFunctorApply.lean#L13-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondCellFunctorApply.lean#L13-L71

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
import Definitions.hex_6e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCellFunctorApply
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
open GlobalTheory GlobalTheory.DetProdCells

theorem GlobalTheory.DetProdCells.cell_scalar_col_one {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (ϖ : kˣ) (B : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin 1) (Fin (u + v))))
    (h00 : B.1 false false = 0) (h10 : B.1 true false = 1) (h11 : (B.1 true true : ℂ) = (v : ℂ) - 1)
    (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i)
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j) :
    cellFunctor f g ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp
      (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom)
      (leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) =
      (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ) • LinearMap.id := by sorry
