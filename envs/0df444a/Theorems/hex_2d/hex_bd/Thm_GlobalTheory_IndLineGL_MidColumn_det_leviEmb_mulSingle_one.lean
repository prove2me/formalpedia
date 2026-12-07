-- Prove2me | Theorems.hex_2d.hex_bd.Thm_GlobalTheory_IndLineGL_MidColumn_det_leviEmb_mulSingle_one
-- name    : GlobalTheory.IndLineGL.MidColumn.det_leviEmb_mulSingle_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:09.773881+00:00
-- url     : https://prove2.me/theorems/2dbd7bec-0ec3-5678-a1ac-146e62302216
-- title:
--   Mid Column: det levi Emb mul Single one
-- statement:
--   The Mid Column construction uses the det levi Emb mul Single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L140-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L140-L146

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.MidColumn.det_leviEmb_mulSingle_one (d : Fin 3 → ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (e : (Σ j, Fin (d j)) ≃ X) (h : GL (Fin (d 1)) k) :
    Matrix.GeneralLinearGroup.det (leviEmb k e (Pi.mulSingle (M := fun j : Fin 3 => GL (Fin (d j)) k) 1 h)) =
      Matrix.GeneralLinearGroup.det h := by sorry
