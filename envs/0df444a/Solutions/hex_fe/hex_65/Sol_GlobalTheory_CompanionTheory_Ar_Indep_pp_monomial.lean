-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Indep.pp_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:49:35.169126+00:00
-- url     : https://prove2.me/submissions/88f50e07-0455-43d6-9b88-1a506e068bd9

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b4.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SabMapId
import Definitions.hex_a5.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MapDomainRelationLiftCommutingSquare
import Definitions.hex_26.hex_13.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPointStatement
import Definitions.hex_a2.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericPointFieldIsoStatement
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ImageCptReflOfGenPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Indep
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Indep
theorem _root_.solution (M : Top.RootModel Ψ N) (II : IntersectionSystem) (m : Option (Ψ × Fin N) →₀ ℕ) (a : ℝ) :
    M.PP II (monomial m a) = a * limUnder (𝓝[>] (0:ℝ)) (fun t => M.arMono II t m) := by
  have : (monomial m a : Top.RPA Ψ N) = a • basisMonomials (Option (Ψ × Fin N)) ℝ m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, Top.RootModel.PP, Module.Basis.constr_basis, smul_eq_mul]
end GlobalTheory.CompanionTheory.Ar.Indep
