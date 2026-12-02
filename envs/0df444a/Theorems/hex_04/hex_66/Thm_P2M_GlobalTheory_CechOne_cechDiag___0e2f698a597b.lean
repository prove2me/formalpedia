-- Prove2me | Theorems.hex_04.hex_66.Thm_P2M_GlobalTheory_CechOne_cechDiag___0e2f698a597b
-- name    : P2M_GlobalTheory_CechOne_cechDiag___0e2f698a597b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:56:46.59875+00:00
-- url     : https://prove2.me/theorems/04666c2d-b9c0-5aeb-b52f-d98993822ae0
-- title:
--   P2 M Global Theory Cech One cech Diag   0e2f698a597b: P2 M Global Theory Cech One cech Diag   0e2f698a597b
-- statement:
--   The P2 M Global Theory Cech One cech Diag   0e2f698a597b construction uses the P2 M Global Theory Cech One cech Diag   0e2f698a597b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyPullbackEqZeroOfCechOneCocycle.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyPullbackEqZeroOfCechOneCocycle.lean#L33-L36

import Mathlib
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
noncomputable section
open GlobalTheory GlobalTheory.CechOne

theorem P2M_GlobalTheory_CechOne_cechDiag___0e2f698a597b {Y X : Scheme.{0}} (f : Y ⟶ X) (i : Fin 3) :
    (cechDiag f).app (op ⦋2⦌) ≫ SimplicialObject.δ (cech f) i = (cechDiag f).app (op ⦋1⦌) := by sorry

alias «GlobalTheory».«CechOne».«cechDiag_δ» := P2M_GlobalTheory_CechOne_cechDiag___0e2f698a597b
