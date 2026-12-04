-- Prove2me | Theorems.hex_28.hex_f6.Thm_GlobalTheory_ProjCoh_subsingleton_coh_top
-- name    : GlobalTheory.ProjCoh.subsingleton_coh_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:31.048168+00:00
-- url     : https://prove2.me/theorems/28f689a7-89b9-51cf-b1af-a6ac36dd6cd9
-- title:
--   Proj Coh: subsingleton coh top
-- statement:
--   The Proj Coh construction uses the subsingleton coh top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsIsoGrCechMapPolyToGamma.lean#L325-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsIsoGrCechMapPolyToGamma.lean#L325-L329

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_37.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NonemptyBasisPolyGrading
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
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
variable {N}

theorem GlobalTheory.ProjCoh.subsingleton_coh_top (hN : 1 ≤ N) {n : ℤ} (hn : -(N : ℤ) ≤ n) :
    Subsingleton (coh (sheafO R N n) N) := by sorry
