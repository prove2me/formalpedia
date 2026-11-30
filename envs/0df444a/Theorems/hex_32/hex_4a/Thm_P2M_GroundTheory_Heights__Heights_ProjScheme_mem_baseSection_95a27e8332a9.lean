-- Prove2me | Theorems.hex_32.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_95a27e8332a9
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_95a27e8332a9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:36:06.59043+00:00
-- url     : https://prove2.me/theorems/324a891d-0194-544a-9e09-301fa591da65
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme mem base Section 95a27e8332a9: P2 M Ground Theory Heights  Heights Proj Scheme mem base Section 95a27e8332a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme mem base Section 95a27e8332a9 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme mem base Section 95a27e8332a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexPointsBase.lean#L74-L89

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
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
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
variable {A N}

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_95a27e8332a9 (p : Spec (.of A)) {f : MvPolynomial (Fin (N + 1)) A} {n : ℕ}
    (hf : f ∈ ProjSpace.grading A N n) :
    f ∈ ((baseSection A N).base p).asHomogeneousIdeal ↔
      MvPolynomial.eval (Pi.single 0 1) f ∈ p.asIdeal := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«mem_baseSection» := P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_95a27e8332a9
