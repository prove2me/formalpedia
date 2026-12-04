-- Prove2me | Theorems.hex_0d.hex_63.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_invariance_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_invariance_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:12.297555+00:00
-- url     : https://prove2.me/theorems/0d631a22-b636-53ed-88f2-fc2adc4ea95e
-- title:
--   SA: averaging invariance holds
-- statement:
--   The SA construction uses the averaging invariance holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACInv.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACInv.lean#L13-L51

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
import Definitions.hex_ff.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_invariance_holds : ACInv := by sorry
