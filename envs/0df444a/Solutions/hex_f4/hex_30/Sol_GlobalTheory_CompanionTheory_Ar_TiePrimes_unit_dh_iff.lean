-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePrimes.unit_dh_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:20:13.848572+00:00
-- url     : https://prove2.me/submissions/67b1a8e0-5a52-4a97-a2f5-397ef82aff91

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_aeval_eq_dh_mul
import Theorems.hex_d2.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_unitAt_pow
import Theorems.hex_e8.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_unitAt_prod
import Theorems.hex_7f.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_unitAt_mul_iff
import Theorems.hex_32.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_dh_mem
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_unit_ratio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {Sc : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ Sc} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
theorem _root_.solution {c c' : ∀ k, J k} {p : Cpt ξ} (h : InChart ξ (seg y) c p)
    (h' : InChart ξ (seg y) c' p) {g : MRing J} {d : K → ℕ} (hg : IsMultiHomog g d) :
    unitAt ξ p (dh y c' g) ↔ unitAt ξ p (dh y c g) := by
  have hc := ne_of_seg h.1
  have hc' := ne_of_seg h'.1
  have e : dh y c' g = dh y c g * ∏ k, (y ⟨k, c k⟩ / y ⟨k, c' k⟩) ^ d k := by
    have e1 := aeval_eq_dh_mul y c hc hg
    have e2 := aeval_eq_dh_mul y c' hc' hg
    have h0 : (∏ k, y ⟨k, c' k⟩ ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc' k)
    simp only [div_pow, Finset.prod_div_distrib]
    rw [← mul_div_assoc, ← e1, e2, mul_div_cancel_right₀ _ h0]
  rw [e]
  exact unitAt_mul_iff (dh_mem h g) (unitAt_prod _ _ fun k _ => unitAt_pow (unit_ratio h h' k) _)
end GlobalTheory.CompanionTheory.Ar.TiePrimes
