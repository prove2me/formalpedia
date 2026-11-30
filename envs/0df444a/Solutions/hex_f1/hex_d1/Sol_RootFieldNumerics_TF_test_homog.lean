-- Prove2me | solution 1 for RootFieldNumerics.TF.test_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:04.339602+00:00
-- url     : https://prove2.me/submissions/fcd066b8-cd17-4494-9670-879c59923d22

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Definitions.hex_91.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TestPolynomialShiftValues
import Theorems.hex_ba.hex_fa.Thm_P2M_RootFieldNumerics_TF_fib_eq__1d761388b054
import Theorems.hex_0d.hex_98.Thm_P2M_RootFieldNumerics_TF_mu_homog__ed5c5be973e4
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_50.hex_b2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_dim_split
import Theorems.hex_4f.hex_74.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_fib_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.TF
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open Formalism.L2.Geo.WeylPolynomialAlgebra Formalism.L2.Geo.BlockVandermondeForms
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics.TF
theorem _root_.solution (j : ℕ) (hj : j ≤ N) : (testPoly j : RP Ψ N).IsHomogeneous (dimFl Ψ N + 1) := by
  unfold testPoly
  rw [fib_eq']
  have h := ((mu_homog' (Ψ := Ψ) (N := N) j).pow (dimX Ψ N j + 1)).mul
    ((isHomogeneous_C _ ((-1 : ℝ) ^ (idxS Ψ N j).card)).mul (fib_homog (Ψ := Ψ) (N := N) j))
  have hD : dimFl Ψ N = dimX Ψ N j + (idxS Ψ N j).card := dim_split j hj
  have e : 1 * (dimX Ψ N j + 1) + (0 + (idxS Ψ N j).card) = dimFl Ψ N + 1 := by omega
  rwa [e] at h
end RootFieldNumerics.TF
