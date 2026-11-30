-- Prove2me | solution 1 for GlobalTheory.DualSide.exact_annihilators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:15:57.970518+00:00
-- url     : https://prove2.me/submissions/6972643e-0191-41db-a3bf-20998d0796ab

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Theorems.hex_6e.hex_75.Thm_GlobalTheory_DualSide_contAction_twDual
import Theorems.hex_4e.hex_1e.Thm_GlobalTheory_DualSide_finite_TDual_pow
import Theorems.hex_23.hex_be.Thm_GlobalTheory_DualSide_mem_range_loc1_twDual_iff
import Theorems.hex_ca.hex_03.Thm_GlobalTheory_Cyc_TwistLift_contAction_charRep
import Theorems.hex_1a.hex_c6.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_mem_range_localization_H1_iff
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_Published_PoitouTate_contAction_charRep
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.DualSide
open GlobalTheory.Published GlobalTheory.Published.PoitouTate
namespace GlobalTheory.DualSide
theorem _root_.solution (h : PoitouTateTotallyComplex)
    (F Ω : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (r : ℕ) (hr : 0 < r) (ζ : Ω)
    (hζ : IsPrimitiveRoot ζ (l ^ r)) :
    ∃ inv : InvFam F Ω l r, IsLocalInvariants ζ inv ∧
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))), ContainsAbove S l →
    ∀ (Av : S → ValuationSubring Ω), (∀ v, IsPlaceOver (Av v) v.1) →
    ∀ (μ : GS Ω (S : Set (HeightOneSpectrum (𝓞 F))) →* (ZMod (l ^ r))ˣ)
      (hμ : μ.comp (toGS Ω _) = cycMod F Ω l r),
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod (l ^ r)) M] [Finite M] [TopologicalSpace M]
      [DiscreteTopology M]
      (ρ : Representation (ZMod (l ^ r)) (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M)
      (hρ : ContAction ρ),
      (∀ x : ∀ v : S, H1 (ρ.comp (locFam S Av v)),
        x ∈ LinearMap.range (loc1 S Av ρ) ↔ ∀ y : H1 (twDual μ ρ),
          ∑ v : S, invAt S Av μ hμ inv v (cupH1H1TwistedDual μ ρ (locFam S Av v)
            (hρ.comp' (continuous_locFam S Av v))
            (resH1 (twDual μ ρ) (locFam S Av v) (continuous_locFam S Av v) y) (x v)) = 0) ∧
      (∀ y : ∀ v : S, H1 ((twDual μ ρ).comp (locFam S Av v)),
        y ∈ LinearMap.range (loc1 S Av (twDual μ ρ)) ↔ ∀ x : H1 ρ,
          ∑ v : S, invAt S Av μ hμ inv v (cupH1H1TwistedDual μ ρ (locFam S Av v)
            (hρ.comp' (continuous_locFam S Av v)) (y v)
            (resH1 ρ (locFam S Av v) (continuous_locFam S Av v) x)) = 0) := by
  obtain ⟨inv, hinv, h⟩ := h F Ω l r hr ζ hζ
  refine ⟨inv, hinv, fun S hS Av hA μ hμ M _ _ _ _ _ ρ hρ => ⟨?_, ?_⟩⟩
  · exact (h S hS Av hA μ hμ M ρ hρ).1.mem_range_localization_H1_iff
  · have := finite_TDual_pow (l := l) (r := r) (M := M)
    exact mem_range_loc1_twDual_iff hρ (h S hS Av hA μ hμ _ (twDual μ ρ)
      (contAction_twDual (contAction_charRep hμ) hρ)).1
end GlobalTheory.DualSide
