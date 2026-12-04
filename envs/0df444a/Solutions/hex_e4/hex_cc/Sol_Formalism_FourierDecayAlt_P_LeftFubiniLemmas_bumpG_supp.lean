-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.bumpG_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:29.429941+00:00
-- url     : https://prove2.me/submissions/3de81588-d080-4085-91b2-c800ba58895d

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Theorems.hex_58.hex_9a.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_sqN_eq
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution (R : ℝ) {y : B.Mat k ρ} (hy : bumpG R y ≠ 0) : B.gN y ≤ Real.sqrt (R ^ 2 + 1) := by
  unfold bumpG at hy
  have h : 0 < R ^ 2 + 1 - sqN y := by
    by_contra hc
    exact hy (Real.smoothTransition.zero_of_nonpos (not_lt.mp hc))
  rw [sqN_eq] at h
  rw [show B.gN y = Real.sqrt (B.gN y ^ 2) from (Real.sqrt_sq (Real.sqrt_nonneg _)).symm]
  exact Real.sqrt_le_sqrt (by linarith)
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
