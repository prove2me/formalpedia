-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:30.07512+00:00
-- url     : https://prove2.me/submissions/00b44d8b-d058-47f1-ad19-c7bce5c9a14a

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_06.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_prime_facts
import Theorems.hex_d9.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_prime_point
import Theorems.hex_ea.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_data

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
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) (Q : Ideal (chartR x c)) (hQ : Q.IsPrime) :
    ∃ q : Cpt ξ, InChart ξ x c q ∧ (∀ a : chartR x c, a ∈ Q ↔ ¬ unitAt ξ q (a : Ω)) ∧
      ∀ g ∈ regAt ξ q, ∃ u v : chartR x c, v ∉ Q ∧ g * (v : Ω) = u := by
  obtain ⟨U, hU, θ, hq, hθ, hr, hs⟩ := chart_data h hc
  let θ' : Γ(X, U) →+* chartR x c := θ.codRestrict (chartR x c) hr
  have hθ' : ∀ r, ((θ' r : chartR x c) : Ω) = θ r := fun r => rfl
  haveI : (Q.comap θ').IsPrime := Ideal.comap_isPrime θ' Q
  obtain ⟨y, hy, e⟩ := prime_point hU ⟨Q.comap θ', inferInstance⟩
  obtain ⟨h', hcq⟩ := (hq y).1 hy
  obtain ⟨f1, f2⟩ := prime_facts h.gen hU θ hθ ⟨y, h'⟩ hy
  simp only [e] at f1 f2
  refine ⟨⟨y, h'⟩, hcq, fun a => ?_, fun g hg => ?_⟩
  · obtain ⟨r, hra⟩ := hs a a.2
    have : a = θ' r := Subtype.ext hra.symm
    rw [this, hθ', ← f1 r]
    rfl
  · obtain ⟨u, v, hv, e'⟩ := f2 g hg
    exact ⟨θ' u, θ' v, hv, e'⟩
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
