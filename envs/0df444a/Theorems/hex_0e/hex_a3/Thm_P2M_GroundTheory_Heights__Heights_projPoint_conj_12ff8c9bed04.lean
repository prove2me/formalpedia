-- Prove2me | Theorems.hex_0e.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04
-- name    : P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:27.260917+00:00
-- url     : https://prove2.me/theorems/0ea31cf8-c978-5537-95f1-ce10b0e8bdbd
-- title:
--   P2 M Ground Theory Heights  Heights proj Point conj 12ff8c9bed04: P2 M Ground Theory Heights  Heights proj Point conj 12ff8c9bed04
-- statement:
--   The P2 M Ground Theory Heights  Heights proj Point conj 12ff8c9bed04 construction uses the P2 M Ground Theory Heights  Heights proj Point conj 12ff8c9bed04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L166-L172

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

theorem P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04 (ρ : A →+* ℂ) (v : CP N) :
    projPoint ((starRingEnd ℂ).comp ρ) (CP.conj v) = projPoint ρ v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«projPoint_conj» := P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04
