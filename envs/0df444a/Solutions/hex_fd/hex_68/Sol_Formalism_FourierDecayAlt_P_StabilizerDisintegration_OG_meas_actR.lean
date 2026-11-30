-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG.meas_actR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:15.532891+00:00
-- url     : https://prove2.me/submissions/832deed0-a50b-4a83-9184-cff67a9ab5df

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_b3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMUpper
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
import Theorems.hex_56.hex_e7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_const
import Theorems.hex_62.hex_95.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
theorem _root_.solution (γ : B.Mat k r) (p : B.SS k r) :
    Measurable fun y : Mt k r => C6.actR γ (Matrix.of y) p := by
  have hy : MeasM fun y : Mt k r => Matrix.of y := measurable_id
  unfold C6.actR
  exact (measurable_const.prodMk (measM_mul hy (measM_const _))).prodMk
    (measurable_const.prodMk (measM_mul (measM_mul (measM_mul (measM_const _) hy) (measM_const _)) (measM_const _)))
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
