-- Prove2me | solution 1 for GlobalTheory.WeightedFormPos.radialBetaPos_of_xiExists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T14:53:18.989794+00:00
-- url     : https://prove2.me/submissions/51ab49bb-4d43-45c6-929f-db6f34f07b24

import Mathlib
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialBetaPosOfXiExists
import Theorems.hex_3a.hex_16.Thm_GlobalTheory_RadialModule_radialBetaPos_of_xiExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.WeightedFormPos
open Formalism.FourierDecayAlt.P.JCx2
theorem _root_.solution (hXi : B.XiExists) : JC.RadialBetaPos := by
  first
  | exact (GlobalTheory.RadialModule.radialBetaPos_of_xiExists hXi)
  | (intros; exact (GlobalTheory.RadialModule.radialBetaPos_of_xiExists hXi))
  | (apply GlobalTheory.RadialModule.radialBetaPos_of_xiExists <;> first | assumption | infer_instance)
