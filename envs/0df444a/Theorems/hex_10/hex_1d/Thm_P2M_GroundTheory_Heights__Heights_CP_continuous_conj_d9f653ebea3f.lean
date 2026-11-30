-- Prove2me | Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
-- name    : P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:20:51.977393+00:00
-- url     : https://prove2.me/theorems/101d82db-bc81-5bd8-8c1f-5e7044566d74
-- title:
--   P2 M Ground Theory Heights  Heights CP continuous conj d9f653ebea3f: P2 M Ground Theory Heights  Heights CP continuous conj d9f653ebea3f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP continuous conj d9f653ebea3f construction uses the P2 M Ground Theory Heights  Heights CP continuous conj d9f653ebea3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L49-L58

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f : Continuous (conj : CP N → CP N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«continuous_conj» := P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
