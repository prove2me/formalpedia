-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lat.exists_of_chart_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:53.618852+00:00
-- url     : https://prove2.me/submissions/0e8b43d5-66fe-4eb9-a23e-477fdc64264f

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.Lat
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Lat
theorem _root_.solution {κ : Type} {x : κ → Ω} (cov : ∀ p : Cpt ξ, ∃ c, InChart ξ x c p) (g : κ → E)
    (hg : ∀ (p : Cpt ξ) (c c' : κ), InChart ξ x c p → InChart ξ x c' p →
      Submodule.span (regAt ξ p) {g c'} = Submodule.span (regAt ξ p) {g c}) :
    ∃ L : Lat ξ E, ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → L p = Submodule.span (regAt ξ p) {g c} :=
  ⟨fun p => Submodule.span (regAt ξ p) {g (cov p).choose}, fun p c hc => hg p c _ hc (cov p).choose_spec⟩
end GlobalTheory.CompanionTheory.Ar.Lat
