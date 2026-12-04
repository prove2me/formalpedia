-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.bumpG_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:26.59035+00:00
-- url     : https://prove2.me/submissions/067b01d0-191c-481b-bd06-63c97cf81076

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Theorems.hex_58.hex_9a.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_sqN_eq
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution {R : ℝ} {y : B.Mat k ρ} (hy : B.gN y ≤ R) : bumpG R y = 1 := by
  unfold bumpG
  apply Real.smoothTransition.one_of_one_le
  have h0 : 0 ≤ B.gN y := Real.sqrt_nonneg _
  have : B.gN y ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hy 2
  rw [sqN_eq]; linarith
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
