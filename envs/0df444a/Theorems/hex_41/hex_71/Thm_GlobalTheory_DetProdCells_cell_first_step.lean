-- Prove2me | Theorems.hex_41.hex_71.Thm_GlobalTheory_DetProdCells_cell_first_step
-- name    : GlobalTheory.DetProdCells.cell_first_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:04.106499+00:00
-- url     : https://prove2.me/theorems/41719a87-5539-5f8b-998e-02ca990645c4
-- title:
--   Det Prod Cells: cell first step
-- statement:
--   The Det Prod Cells construction uses the cell first step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetPairFiltrationLeft.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetPairFiltrationLeft.lean#L20-L33

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_3a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquivStatement
import Definitions.hex_db.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCellFunctorApplyStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationLeft
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.DetProdCells.cell_first_step (χ₁ χ₂ : kˣ →* ℂˣ) (h₁ : IsSmoothChar χ₁) (h₂ : IsSmoothChar χ₂) (u v : ℕ)
    (bb : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin 1) (Fin (u + v)))) (hbb : bb = cellFirst u v)
    (σ : Representation ℂ (Levi k (Two (Fin 1) (Fin (u + v)))) Y)
    (hσ : ∀ (f : ∀ i, (Σ j, Fin (bb.1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i)
      (g : ∀ j, (Σ i, Fin (bb.1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j),
      Nonempty (σ.Equiv (cellFunctor f g ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp
        (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom)))) :
    Nonempty (Representation.Equiv (σ.comp (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom)
      (extTensor (detRep (Fin 1) (χ₁ * absPow k (-(u : ℂ) / 2)))
        (prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂)))) := by sorry
