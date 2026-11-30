-- Prove2me | Theorems.hex_30.hex_56.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_eq_conj_4fd65593d4c2
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_eq_conj_4fd65593d4c2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:23.058403+00:00
-- url     : https://prove2.me/theorems/30563109-de40-5b51-bdc0-e1847d36f5ac
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk eq conj 4fd65593d4c2: P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk eq conj 4fd65593d4c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk eq conj 4fd65593d4c2 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk eq conj 4fd65593d4c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean#L54-L60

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

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_eq_conj_4fd65593d4c2 {p : X.X} {w w' : Fin (N + 1) → ℂ} (c : ℂˣ)
    (hw : w' = (c : ℂ) • CP.conjVec w) (h : IsOver ρ w (X.ι.base p))
    (h' : IsOver ((starRingEnd ℂ).comp ρ) w' (X.ι.base p)) :
    X.evalStalk h' = (starRingEnd ℂ).comp (X.evalStalk h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«evalStalk_eq_conj» := P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_eq_conj_4fd65593d4c2
