-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.ExRefEff.tele
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:21:37.905852+00:00
-- url     : https://prove2.me/submissions/a388f357-54b2-4632-a0d6-1f054cc19ff1

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_f2.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerDegreeStatement
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_6d.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalReferenceGapPositiveStatement
import Definitions.hex_28.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReferenceGeometryMultihomogFormStatement
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_ba.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEffectiveWeightSection
import Theorems.hex_b4.hex_b9.Thm_PositivityTheory_Xgp_poly_delta_tele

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff
theorem _root_.solution (F : ℕ → ℤ) (k M : ℕ) (hk : k ≤ M) :
    ∑ n ∈ Finset.range M, (if k ≤ n then F n - F (n + 1) else 0) = F k - F M := by
  induction M with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ M ih =>
    rcases Nat.lt_or_ge M k with h | h
    · have : k = M + 1 := by omega
      subst this
      rw [Finset.sum_eq_zero]
      · simp
      intro n hn
      simp only [Finset.mem_range] at hn
      rw [if_neg (by omega)]
    · rw [Finset.sum_range_succ, ih h, if_pos h]; ring
