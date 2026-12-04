-- Prove2me | Theorems.hex_07.hex_9f.Thm_P2M_GroundTheory_Automorphic_GL2Classical_conj_ne_zero__d4f62fa32d52
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_conj_ne_zero__d4f62fa32d52
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:38.434263+00:00
-- url     : https://prove2.me/theorems/079f4e7e-0821-5a02-97d5-056a32fe3a97
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical conj ne zero  d4f62fa32d52: P2 M Ground Theory Automorphic GL2 Classical conj ne zero  d4f62fa32d52
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical conj ne zero  d4f62fa32d52 construction uses the P2 M Ground Theory Automorphic GL2 Classical conj ne zero  d4f62fa32d52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean#L262-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean#L262-L262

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

theorem P2M_GroundTheory_Automorphic_GL2Classical_conj_ne_zero__d4f62fa32d52 {w : ℂ} (hw : w ≠ 0) : starRingEnd ℂ w ≠ 0 := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«conj_ne_zero'» := P2M_GroundTheory_Automorphic_GL2Classical_conj_ne_zero__d4f62fa32d52
