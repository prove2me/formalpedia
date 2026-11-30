-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicHeis.mul_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:30.752644+00:00
-- url     : https://prove2.me/submissions/0c7aaf05-9655-4b75-9387-1e7f407256ba

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
namespace GlobalTheory.CompanionTheory.AdelicHeis
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {c : R → ℂ}
    (h : IsLocallyConstant c) {κ : Type} [Fintype κ] (y x₁ : κ → R) {g : (κ → R) → ℂ} (hg : g ∈ SB (κ → R)) :
    (fun x => c (x ⬝ᵥ y) * g (x + x₁)) ∈ SB (κ → R) := by
  have h1 : IsLocallyConstant fun x : κ → R => c (x ⬝ᵥ y) :=
    h.comp_continuous (f := fun x : κ → R => x ⬝ᵥ y) (by unfold dotProduct; fun_prop)
  have h2 : IsLocallyConstant fun x : κ → R => g (x + x₁) :=
    hg.1.comp_continuous (f := fun x : κ → R => x + x₁) (by fun_prop)
  have h3 : HasCompactSupport fun x : κ → R => g (x + x₁) := hg.2.comp_homeomorph (Homeomorph.addRight x₁)
  exact ⟨h1.mul h2, h3.mul_left⟩
end GlobalTheory.CompanionTheory.AdelicHeis
