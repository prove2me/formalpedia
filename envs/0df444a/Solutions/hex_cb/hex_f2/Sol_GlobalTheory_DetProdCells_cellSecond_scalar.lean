-- Prove2me | solution 1 for GlobalTheory.DetProdCells.cellSecond_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:51.937133+00:00
-- url     : https://prove2.me/submissions/a8533ca5-98f9-4809-bd7e-551eb7a9ea71

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
import Definitions.hex_6e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCellFunctorApply
import Theorems.hex_2a.hex_6b.Thm_GlobalTheory_DetProdCells_cell_scalar_col_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows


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
namespace GlobalTheory.DetProdCells
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (hv : 1 ≤ v) (ϖ : kˣ), ∃ (f : ∀ i, (Σ j, Fin ((GlobalTheory.DetProdCells.cellSecond u v hv).1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i) (g : ∀ j, (Σ i, Fin ((GlobalTheory.DetProdCells.cellSecond u v hv).1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j), ∀ w, cellFunctor f g ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom) (leviTwo k (Fin 1) (Fin (u + v)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1)) w = (((χ₂ * absPow k ((1 - (v : ℂ)) / 2)) ϖ : ℂˣ) : ℂ) • w := by
  intro k _ _ _ _ χ₁ χ₂ u v hv ϖ
  have h11 : ((cellSecond u v hv).1 true true : ℂ) = (v : ℂ) - 1 := by
    rw [show (cellSecond u v hv).1 true true = v - 1 from rfl, Nat.cast_sub hv, Nat.cast_one]
  exact ⟨(cellSecond u v hv).nonempty_rows.some, (cellSecond u v hv).nonempty_cols.some, fun w =>
    LinearMap.congr_fun (cell_scalar_col_one χ₁ χ₂ u v ϖ (cellSecond u v hv) rfl rfl h11 _ _) w⟩
end GlobalTheory.DetProdCells
