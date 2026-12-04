-- Prove2me | Theorems.hex_00.hex_43.Thm_GroundTheory_Automorphic_GL2Classical_matrix_eq_combo
-- name    : GroundTheory.Automorphic.GL2Classical.matrix_eq_combo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:14:50.623221+00:00
-- url     : https://prove2.me/theorems/0043335a-cce2-535b-b82b-5d77c1be6233
-- title:
--   GL2 Classical: matrix eq combo
-- statement:
--   The GL2 Classical construction uses the matrix eq combo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L161-L166

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.GL2Classical.matrix_eq_combo (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B = (((B 0 1 + B 1 0) / 2 + I * (B 0 0 - B 1 1) / 2) / 2) • raiseMat +
      (((B 0 1 + B 1 0) / 2 - I * (B 0 0 - B 1 1) / 2) / 2) • lowerMat +
      ((B 0 1 - B 1 0) / 2) • rotMat + ((B 0 0 + B 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by sorry
