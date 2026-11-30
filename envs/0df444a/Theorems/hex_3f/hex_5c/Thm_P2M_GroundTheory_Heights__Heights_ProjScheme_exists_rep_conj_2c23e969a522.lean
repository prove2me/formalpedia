-- Prove2me | Theorems.hex_3f.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_exists_rep_conj_2c23e969a522
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_exists_rep_conj_2c23e969a522
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:23.326455+00:00
-- url     : https://prove2.me/theorems/3f5c3a54-942b-5ef5-8d82-b6566c9b6bed
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme exists rep conj 2c23e969a522: P2 M Ground Theory Heights  Heights Proj Scheme exists rep conj 2c23e969a522
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme exists rep conj 2c23e969a522 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme exists rep conj 2c23e969a522 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L46-L52

import Mathlib
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Definitions.hex_77.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FinrankFibreAtOfIsInvertibleSheaf
import Definitions.hex_f6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexFibre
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N) {ρ : A →+* ℂ}

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_exists_rep_conj_2c23e969a522 (v : CP N) : ∃ c : ℂˣ, (CP.conj v).rep = (c : ℂ) • CP.conjVec v.rep := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«exists_rep_conj» := P2M_GroundTheory_Heights__Heights_ProjScheme_exists_rep_conj_2c23e969a522
