-- Prove2me | Theorems.hex_3a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3
-- name    : P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:22.464701+00:00
-- url     : https://prove2.me/theorems/3a8991fd-3878-45ec-a81d-390fcb437da4
-- title:
--   P2 M Ground Theory Heights  Heights is Closed set Of mem proj Point 1f3c9bbb2aa3: P2 M Ground Theory Heights  Heights is Closed set Of mem proj Point 1f3c9bbb2aa3
-- statement:
--   The P2 M Ground Theory Heights  Heights is Closed set Of mem proj Point 1f3c9bbb2aa3 construction uses the P2 M Ground Theory Heights  Heights is Closed set Of mem proj Point 1f3c9bbb2aa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L155-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L155-L164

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
variable {A : Type*} [CommRing A]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3 (ρ : A →+* ℂ) {f : MvPolynomial (Fin (N + 1)) A} {d : ℕ}
    (hf : f ∈ ProjSpace.grading A N d) :
    IsClosed {v : CP N | f ∈ (projPoint ρ v).asHomogeneousIdeal} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isClosed_setOf_mem_projPoint» := P2M_GroundTheory_Heights__Heights_isClosed_setOf_mem_projPoint_1f3c9bbb2aa3
