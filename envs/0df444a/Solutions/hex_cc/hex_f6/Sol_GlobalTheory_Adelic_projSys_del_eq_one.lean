-- Prove2me | solution 1 for GlobalTheory.Adelic.projSys.del_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:12:10.317337+00:00
-- url     : https://prove2.me/submissions/149e8116-320e-4318-a619-b7887654e438

import Mathlib
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Theorems.hex_72.hex_0a.Thm_P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
import Theorems.hex_05.hex_00.Thm_GlobalTheory_ProjCoh_chi_sheafO_eq_eval
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_37.hex_00.Thm_GlobalTheory_interNum_const_of_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k] (M : ℕ)
open GlobalTheory.Adelic.projSys
namespace GlobalTheory.Adelic.projSys
theorem _root_.solution : (projSys k M).del = 1 := by
  have h := interNum_const_of_polynomial k (structureModule (PSpace k M)) (O1_isLB k M) (d := M)
    (Polynomial.preHilbertPoly ℚ M 0) (Polynomial.natDegree_preHilbertPoly ℚ M 0).le
    (ProjCoh.chi_sheafO_eq_eval k M)
  rw [Polynomial.coeff_preHilbertPoly_self, mul_inv_cancel₀ (Nat.cast_ne_zero.2 M.factorial_ne_zero)] at h
  rw [LinSys.del, algebraΓ_eq]
  exact_mod_cast h
end GlobalTheory.Adelic.projSys
