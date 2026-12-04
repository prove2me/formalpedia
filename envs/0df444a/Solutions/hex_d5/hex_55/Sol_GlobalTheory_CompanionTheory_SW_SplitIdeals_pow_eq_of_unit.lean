-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SplitIdeals.pow_eq_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:25:57.279835+00:00
-- url     : https://prove2.me/submissions/60751c9c-9f05-4009-a55f-0b3142d53abe

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
theorem _root_.solution (Rs : Subring K) (ϖ : K) (hϖ0 : ϖ ≠ 0) (hϖR : ϖ ∈ Rs) (hϖ' : ϖ⁻¹ ∉ Rs)
    {i j : ℕ} {a a' : K} (ha : a ∈ Rs) (ha' : a' ∈ Rs) (haa : a * a' = 1)
    (h : ϖ ^ i = ϖ ^ j * a) : i = j := by
  have key : ∀ (k : ℕ) (c : K), c ∈ Rs → ϖ ^ (k + 1) * c = 1 → False := by
    intro k c hc h
    apply hϖ'
    have e : ϖ ^ k * c = ϖ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← h]; ring)
    rw [← e]
    exact Rs.mul_mem (Rs.pow_mem hϖR k) hc
  rcases lt_trichotomy i j with hl | hl | hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
    exact (key k a ha (mul_left_cancel₀ (pow_ne_zero i hϖ0) (by
      linear_combination -h))).elim
  · exact hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
    exact (key k a' ha' (mul_left_cancel₀ (pow_ne_zero j hϖ0) (by
      linear_combination a' * h + ϖ ^ j * haa))).elim
end GlobalTheory.CompanionTheory.SW.SplitIdeals
