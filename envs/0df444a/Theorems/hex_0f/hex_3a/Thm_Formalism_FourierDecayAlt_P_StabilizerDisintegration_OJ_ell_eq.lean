-- Prove2me | Theorems.hex_0f.hex_3a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OJ_ell_eq
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.OJ.ell_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:46:47.295849+00:00
-- url     : https://prove2.me/theorems/0f3a5023-518d-5ac3-a835-60cca32498dc
-- title:
--   OJ: ell eq
-- statement:
--   The OJ construction uses the ell eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RearrSymm.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RearrSymm.lean#L35-L47

import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
import Definitions.hex_03.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrApply
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_ell_eq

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

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.OJ.ell_eq (z : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) : ell k r z g = C2.simpleUp (C2.uMap k r z g) := by sorry
