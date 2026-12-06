-- Prove2me | solution 1 for GlobalTheory.SmGL.RowOneCell.cell_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:37.956484+00:00
-- url     : https://prove2.me/submissions/f3c14f99-bb83-4d8b-9ab4-bc64771a80b7

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_4f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRowStatement
import Definitions.hex_d1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnFalseStatement
import Definitions.hex_73.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrueStatement
import Definitions.hex_c0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTransposedTwoBlock
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_SmGL_RowOneCell_eq_sz
import Theorems.hex_5d.hex_7d.Thm_GlobalTheory_SmGL_RowOneCell_isSmooth_colRep
import Theorems.hex_d0.hex_7e.Thm_GlobalTheory_T_normalised_induction_product_parabolic_piTensor
import Theorems.hex_ab.hex_67.Thm_GlobalTheory_T_parabolic_induction_column_false
import Theorems.hex_39.hex_47.Thm_GlobalTheory_T_parabolic_induction_column_true
import Theorems.hex_16.hex_f6.Thm_GlobalTheory_T_relative_jacquet_rep_equiv_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ)
    (B : SizeMatrix (Two (Fin u) (Fin (v + 1))) (Two (Fin 1) (Fin (u + v)))), B.1 true false = 1 →
    ∃ (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin u) (Fin (v + 1)) i)
      (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j),
      Nonempty (Representation.Equiv ((cellFunctor f g ((extTensor (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)).comp
        (leviTwo k (Fin u) (Fin (v + 1))).symm.toMonoidHom)).comp
          (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom)
        (extTensor (detRep (Fin 1) (χ₂ * absPow k (-(v : ℂ) / 2)))
          (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) (χ₂ * absPow k (1 / 2)))))) := by
  intro k _ _ _ _ χ₁ χ₂ h₁ h₂ u v B hB
  obtain ⟨b, hb⟩ := B
  have hb' : b = sz u v := eq_sz b hb hB
  subst hb'
  refine Exists.intro (rowPart u v) ?_
  refine Exists.intro (colPart u v) ?_
  exact ⟨((GlobalTheory.LocGL.compEquiv ((CellSemis.relIndEquiv (colPart u v) (GlobalTheory.T.relative_jacquet_rep_equiv_row χ₁ χ₂ u v).some).trans
    (GlobalTheory.T.normalised_induction_product_parabolic_piTensor k Bool Bool (Two (Fin 1) (Fin (u + v))) (fun j i => Fin (sz u v i j)) (colPart u v)
      (fun _ => ℂ ⊗[ℂ] ℂ) (colRep χ₁ χ₂ u v) (isSmooth_colRep h₁ h₂ u v)).some)
    (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom).trans
      (GlobalTheory.JacFactor.piTensorBoolEquiv _)).trans
        (extTensorEquiv (GlobalTheory.T.parabolic_induction_column_false χ₁ χ₂ h₂ u v).some (GlobalTheory.T.parabolic_induction_column_true χ₁ χ₂ u v).some)⟩
