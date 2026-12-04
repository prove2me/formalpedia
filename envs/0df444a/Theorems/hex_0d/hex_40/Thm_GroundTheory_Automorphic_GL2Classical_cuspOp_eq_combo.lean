-- Prove2me | Theorems.hex_0d.hex_40.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_eq_combo
-- name    : GroundTheory.Automorphic.GL2Classical.cuspOp_eq_combo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:15:03.566506+00:00
-- url     : https://prove2.me/theorems/0d40acff-f6d2-5c83-a3f3-a4ddea01c34d
-- title:
--   GL2 Classical: cusp Op eq combo
-- statement:
--   The GL2 Classical construction uses the cusp Op eq combo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L168-L173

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

theorem GroundTheory.Automorphic.GL2Classical.cuspOp_eq_combo (B : Matrix (Fin 2) (Fin 2) ℂ) :
    cuspOp B = (((B 0 1 + B 1 0) / 2 + I * (B 0 0 - B 1 1) / 2) / 2) • Rop +
      (((B 0 1 + B 1 0) / 2 - I * (B 0 0 - B 1 1) / 2) / 2) • Lop +
      ((B 0 1 - B 1 0) / 2) • Jop + ((B 0 0 + B 1 1) / 2) • Zop := by sorry
