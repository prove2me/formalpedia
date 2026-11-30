-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lat.isVB_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:26:56.341058+00:00
-- url     : https://prove2.me/submissions/cdaee346-266d-484b-9439-f9287a5dbf43

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Theorems.hex_af.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVB_one_of_chart_generators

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
variable {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Lat
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] (h : CoordTie o ξ x) {d : ℕ} {L : Lat ξ Ω}
    (hL : ∀ (p : Cpt ξ) (c : κ), InChart ξ x c p → L p = Submodule.span (regAt ξ p) {x c ^ d}) :
    L.IsVB 1 ⊤ :=
  isVB_one_of_chart_generators h hL (fun _ hc => pow_ne_zero _ hc) fun c hc => by
    refine eq_top_iff.2 fun z _ => Submodule.mem_span_singleton.2 ⟨z / x c ^ d, ?_⟩
    rw [smul_eq_mul, div_mul_cancel₀ _ (pow_ne_zero _ hc)]
end GlobalTheory.CompanionTheory.Ar.Lat
