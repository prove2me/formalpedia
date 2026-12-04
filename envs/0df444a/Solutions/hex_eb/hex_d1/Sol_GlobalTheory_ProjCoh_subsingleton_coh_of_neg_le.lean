-- Prove2me | solution 1 for GlobalTheory.ProjCoh.subsingleton_coh_of_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:08.598184+00:00
-- url     : https://prove2.me/submissions/38e2f0e1-8638-469f-b5c5-3808c6c0fedf

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_37.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NonemptyBasisPolyGrading
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Theorems.hex_28.hex_f6.Thm_GlobalTheory_ProjCoh_subsingleton_coh_top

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory
open GlobalTheory.ProjCoh
open MvPolynomial Twist
open GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R] (N : ℕ)
namespace GlobalTheory.ProjCoh
theorem _root_.solution {n : ℤ} (hn : -(N : ℤ) ≤ n) {p : ℕ} (hp : 0 < p) :
    Subsingleton (coh (sheafO R N n) p) := by
  by_cases h : p = N
  · subst h
    exact subsingleton_coh_top R hp hn
  · exact subsingleton_coh R N n hp.ne' h
end GlobalTheory.ProjCoh
