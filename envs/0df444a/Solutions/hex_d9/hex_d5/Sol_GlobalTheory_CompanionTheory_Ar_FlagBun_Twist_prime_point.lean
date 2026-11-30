-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.prime_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:19:05.03906+00:00
-- url     : https://prove2.me/submissions/68b50d9c-1799-4a2a-8e7e-1900081e9934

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
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (P : PrimeSpectrum Γ(X, U)) :
    ∃ (y : X) (hy : y ∈ U), hU.primeIdealOf ⟨y, hy⟩ = P := by
  have hy : hU.fromSpec P ∈ U := by
    have : hU.fromSpec P ∈ Set.range hU.fromSpec := ⟨P, rfl⟩
    rwa [hU.range_fromSpec] at this
  refine ⟨_, hy, ?_⟩
  apply hU.fromSpec.isOpenEmbedding.injective
  exact hU.fromSpec_primeIdealOf ⟨_, hy⟩
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
