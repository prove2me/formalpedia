-- Prove2me | Theorems.hex_27.hex_cd.Thm_GroundTheory_Automorphic_GL2Classical_coe_finRepCusp_apply
-- name    : GroundTheory.Automorphic.GL2Classical.coe_finRepCusp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:51:03.876746+00:00
-- url     : https://prove2.me/theorems/27cd582d-3007-5fb0-89a8-a6f5f6460968
-- title:
--   GL2 Classical: coe fin Rep Cusp apply
-- statement:
--   The GL2 Classical construction uses the coe fin Rep Cusp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L48-L50

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.coe_finRepCusp_apply (g : FiniteAdelicGL ℚ 2) (ψ : cuspForms ℚ 2) (x : AdelicGL ℚ 2) :
    ((finRepCusp ℚ 2 g ψ : cuspForms ℚ 2) : AdelicGL ℚ 2 → ℂ) x = (ψ : AdelicGL ℚ 2 → ℂ) (x * finEmb ℚ 2 g) := by sorry
