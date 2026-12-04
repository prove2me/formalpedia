-- Prove2me | Theorems.hex_24.hex_2b.Thm_GroundTheory_Automorphic_GL2Classical_archCompactRepCusp_cuspOp
-- name    : GroundTheory.Automorphic.GL2Classical.archCompactRepCusp_cuspOp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:49:52.994439+00:00
-- url     : https://prove2.me/theorems/242bb6b7-7f26-5bc1-b0ec-63bb634aed40
-- title:
--   GL2 Classical: arch Compact Rep Cusp cusp Op
-- statement:
--   The GL2 Classical construction uses the arch Compact Rep Cusp cusp Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean#L205-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean#L205-L221

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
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
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.archCompactRepCusp_cuspOp (x : archCompact ℚ 2) {B B' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : kMatC x * B = B' * kMatC x) (ψ : cuspForms ℚ 2) :
    archCompactRepCusp ℚ 2 x (cuspOp B ψ) = cuspOp B' (archCompactRepCusp ℚ 2 x ψ) := by sorry
