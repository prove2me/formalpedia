-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.combLine_smooth_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:49:11.788132+00:00
-- url     : https://prove2.me/submissions/60571e5b-4cd8-443d-8588-2d6a25649faf

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_12.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution :
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (J : Type) [Fintype J] (ℓ : J → HermLine ι) (n : J → ℤ), ((∀ j, IsSmoothHerm (ℓ j)) → IsSmoothHerm (combLine ℓ n)) ∧ ((∀ j, IsConjInvariantH (ℓ j)) → IsConjInvariantH (combLine ℓ n)) ∧ IsSmoothHerm (trivLine ι) := by
  intro K _ ι _ J _ ℓ n
  refine ⟨fun hs => ?_, fun hc => ?_, ?_⟩
  · refine contDiffOn_prod fun j _ => ?_
    intro z hz
    have h0 : (ℓ j).h z ≠ 0 := ((ℓ j).pos z hz).ne'
    have hf := hs j z hz
    have key : ∀ m : ℤ, ContDiffWithinAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => (ℓ j).h z ^ m)
        {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} z := by
      intro m
      cases m with
      | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow k
      | negSucc k =>
        simp only [zpow_negSucc]
        exact (hf.pow (k + 1)).inv (pow_ne_zero _ h0)
    exact key _
  · intro z
    show (∏ j, (ℓ j).h _ ^ n j) = ∏ j, (ℓ j).h z ^ n j
    simp only [hc _ z]
  · exact contDiffOn_const
end GlobalTheory.CompanionTheory.Ar.Top
