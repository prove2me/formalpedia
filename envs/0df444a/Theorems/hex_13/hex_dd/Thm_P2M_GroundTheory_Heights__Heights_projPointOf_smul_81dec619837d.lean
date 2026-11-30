-- Prove2me | Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_projPointOf_smul_81dec619837d
-- name    : P2M_GroundTheory_Heights__Heights_projPointOf_smul_81dec619837d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:46.987723+00:00
-- url     : https://prove2.me/theorems/13dd00bc-c254-4ac5-a625-82f0b97e49a7
-- title:
--   P2 M Ground Theory Heights  Heights proj Point Of smul 81dec619837d: P2 M Ground Theory Heights  Heights proj Point Of smul 81dec619837d
-- statement:
--   The P2 M Ground Theory Heights  Heights proj Point Of smul 81dec619837d construction uses the P2 M Ground Theory Heights  Heights proj Point Of smul 81dec619837d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L132-L136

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

theorem P2M_GroundTheory_Heights__Heights_projPointOf_smul_81dec619837d (ρ : A →+* ℂ) {w : Fin (N + 1) → ℂ} (hw : w ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projPointOf ρ (c • w) (smul_ne_zero hc hw) = projPointOf ρ w hw := by sorry

alias «GroundTheory».«Heights₂».«Heights».«projPointOf_smul» := P2M_GroundTheory_Heights__Heights_projPointOf_smul_81dec619837d
