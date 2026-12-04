-- Prove2me | Theorems.hex_23.hex_4c.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:50:39.716497+00:00
-- url     : https://prove2.me/theorems/234c9f71-6dd8-54bd-8947-f318297bd7b4
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical gk Module Cusp   eq cusp Op 9106f542eca6: P2 M Ground Theory Automorphic GL2 Classical gk Module Cusp   eq cusp Op 9106f542eca6
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical gk Module Cusp   eq cusp Op 9106f542eca6 construction uses the P2 M Ground Theory Automorphic GL2 Classical gk Module Cusp   eq cusp Op 9106f542eca6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean#L81-L86

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing

theorem P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6 (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    (gkModuleCusp ℚ 2).ρ X = cuspOp ((lieRealMat X).map (↑)) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«gkModuleCusp_ρ_eq_cuspOp» := P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6
