-- Prove2me | Theorems.hex_23.hex_a9.Thm_GroundTheory_Automorphic_GL2Classical_posIdele_fst_rat
-- name    : GroundTheory.Automorphic.GL2Classical.posIdele_fst_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:36:04.434646+00:00
-- url     : https://prove2.me/theorems/23a9c450-07b1-53bf-a8f4-c6d9dca7a288
-- title:
--   GL2 Classical: pos Idele fst rat
-- statement:
--   The GL2 Classical construction uses the pos Idele fst rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslates.lean#L187-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslates.lean#L187-L195

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.posIdele_fst_rat (r : ℝ) (hr : 0 < r) :
    ((Reduction.posIdele (K := ℚ) r hr : Global.IdeleGroup ℚ) : 𝔸[ℚ]).1 =
      Global.RationalIdeles.realEquiv.symm r := by sorry
