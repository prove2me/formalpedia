-- Prove2me | Theorems.hex_06.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_prime_facts
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.prime_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:27.660338+00:00
-- url     : https://prove2.me/theorems/065d61ff-dc11-4d97-8132-e2e4071ea019
-- title:
--   Twist: prime facts
-- statement:
--   The Twist construction uses the prime facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L35-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L35-L54

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.prime_facts (h : IsCptGen ξ) {U : X.Opens} (hU : IsAffineOpen U) (θ : Γ(X, U) →+* Ω)
    (hθ : ∀ (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)), genMap ξ q ((X.presheaf.germ U q.1 hq).hom r) = θ r)
    (q : Cpt ξ) (hq : q.1 ∈ U) :
    (∀ r, r ∈ (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal ↔ ¬ unitAt ξ q (θ r)) ∧
    ∀ g ∈ regAt ξ q, ∃ u v, v ∉ (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal ∧ g * θ v = θ u := by sorry
