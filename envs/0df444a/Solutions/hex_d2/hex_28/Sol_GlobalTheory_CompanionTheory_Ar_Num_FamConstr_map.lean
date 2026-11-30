-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamConstr.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:41.122585+00:00
-- url     : https://prove2.me/submissions/c9e9413f-e364-44b5-a5fc-8417492c05e2

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
variable (o : Type) [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
variable {x : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamConstr
theorem _root_.solution (g : V →+ V₁) (hg : ∀ (a : Ω) (v : V), g (a • v) = a • g v)
    {A : (∀ k, ι k) → AddSubgroup V} (hA : IsLatFamily o x A) :
    IsLatFamily o x fun c => (A c).map g := by
  refine ⟨fun c hc a ha v hv => ?_, fun c t hc ht v hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hv
    exact AddSubgroup.mem_map.2 ⟨a • u, hA.1 c hc a ha u hu, hg a u⟩
  · obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hv
    obtain ⟨m, hm⟩ := hA.2 c t hc ht u hu
    exact ⟨m, AddSubgroup.mem_map.2 ⟨_, hm, hg _ u⟩⟩
end GlobalTheory.CompanionTheory.Ar.Num.FamConstr
