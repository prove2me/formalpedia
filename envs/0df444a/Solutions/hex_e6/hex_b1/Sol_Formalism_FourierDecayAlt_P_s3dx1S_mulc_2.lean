-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.s3dx1S_mulc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:30:15.448485+00:00
-- url     : https://prove2.me/submissions/e66b46b7-31c1-40f5-8be5-e65294ad74c1

import Mathlib
import Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
variable {k r : ℕ}
theorem solution :
    Continuous (fun p : Mt k r × Mt k r => (fun i j => (Matrix.of p.1 * Matrix.of p.2) i j : Mt k r)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
