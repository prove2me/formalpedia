-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.TestRest.sum_high
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:55:24.08131+00:00
-- url     : https://prove2.me/submissions/728763e6-8105-4ef1-a5e9-7714b2247305

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_51.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_RestAt
import Definitions.hex_c1.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePowerSumMulZeroStatement
import Definitions.hex_11.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RemainderTermSummableStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_dc.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBound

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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TestRest
namespace GlobalTheory.CompanionTheory.Ar.Top.TestRest
theorem _root_.solution {M : Type*} [AddCommMonoid M] {j k : ℕ} (g : Fin (j + k) → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (j + k) => j ≤ (i : ℕ)), g i =
      ∑ b : Fin k, g (Fin.natAdd j b) := by
  rw [Finset.sum_filter, Fin.sum_univ_add]
  have h1 : ∀ a : Fin j, ¬ j ≤ ((Fin.castAdd k a : Fin (j + k)) : ℕ) := fun a => not_le.2 a.isLt
  rw [Finset.sum_eq_zero (fun a _ => if_neg (h1 a)), zero_add]
  exact Finset.sum_congr rfl fun b _ => if_pos (show j ≤ j + (b : ℕ) by omega)
end GlobalTheory.CompanionTheory.Ar.Top.TestRest
