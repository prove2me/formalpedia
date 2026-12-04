-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.zjH_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:58.798476+00:00
-- url     : https://prove2.me/submissions/7b96e6ce-732e-4e65-9114-22c88c0fa8ea

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_e4.hex_c8.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_detM_zero
import Theorems.hex_c1.hex_6c.Thm_Formalism_FourierDecayAlt_P_level_determinant_z


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (η : U.XiH p 0 σ) (Z : G.Mat 0) :
    (U.ZjH σ d η Z).det = (U.hMat σ d).det := by
  rw [Formalism.FourierDecayAlt.P.level_determinant_z, detM_zero, mul_one]
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
