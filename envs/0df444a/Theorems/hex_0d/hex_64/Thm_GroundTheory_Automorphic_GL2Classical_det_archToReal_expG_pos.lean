-- Prove2me | Theorems.hex_0d.hex_64.Thm_GroundTheory_Automorphic_GL2Classical_det_archToReal_expG_pos
-- name    : GroundTheory.Automorphic.GL2Classical.det_archToReal_expG_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:56:47.098569+00:00
-- url     : https://prove2.me/theorems/0d64c711-f8dc-41a7-a90c-fc1d19520f55
-- title:
--   GL2 Classical: det arch To Real exp G pos
-- statement:
--   The GL2 Classical construction uses the det arch To Real exp G pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L28-L39

import Mathlib
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global

theorem GroundTheory.Automorphic.GL2Classical.det_archToReal_expG_pos (X : archLie ℚ 2) :
    0 < (archToReal ((isExpLieAlgebra ℚ 2).expG X)).det.val := by sorry
