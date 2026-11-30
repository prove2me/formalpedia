-- Prove2me | Theorems.hex_43.hex_d3.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OJ_psi_prod
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.OJ.psi_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:46:55.017459+00:00
-- url     : https://prove2.me/theorems/43d3db32-dc9c-5161-be43-85808bdf5c70
-- title:
--   OJ: psi prod
-- statement:
--   The OJ construction uses the psi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RearrSymm.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RearrSymm.lean#L49-L56

import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
import Definitions.hex_03.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrApply
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OJ
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.OJ.psi_prod (a b : ℂ) :
    Complex.exp (Complex.I * (((1 : ℝ) * (cStd * a).re - (1 : ℝ) * (cStd * b).re : ℝ) : ℂ)) =
      C2.psiC cStd a * star (C2.psiC cStd b) := by sorry
