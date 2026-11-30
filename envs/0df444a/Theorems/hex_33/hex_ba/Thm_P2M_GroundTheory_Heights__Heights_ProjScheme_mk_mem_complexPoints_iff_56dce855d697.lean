-- Prove2me | Theorems.hex_33.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_mk_mem_complexPoints_iff_56dce855d697
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_mk_mem_complexPoints_iff_56dce855d697
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:55.576404+00:00
-- url     : https://prove2.me/theorems/33bab7bb-2d86-5c80-a464-e716153e489e
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme mk mem complex Points iff 56dce855d697: P2 M Ground Theory Heights  Heights Proj Scheme mk mem complex Points iff 56dce855d697
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme mk mem complex Points iff 56dce855d697 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme mk mem complex Points iff 56dce855d697 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPoints.lean#L72-L77

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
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
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] ProjScheme.isClosedImmersion
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
variable (X : ProjScheme A N)

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_mk_mem_complexPoints_iff_56dce855d697 (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (hw : w ≠ 0) :
    Projectivization.mk ℂ w hw ∈ X.complexPoints ρ ↔
      ∀ d, ∀ f ∈ ProjSpace.grading A N d, f ∈ X.ideal → evalAt ρ w f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«mk_mem_complexPoints_iff» := P2M_GroundTheory_Heights__Heights_ProjScheme_mk_mem_complexPoints_iff_56dce855d697
