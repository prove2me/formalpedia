-- Prove2me | Theorems.hex_22.hex_68.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfNFZ
-- name    : Formalism.FourierDecayAlt.P5.thmPActualOfNFZ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:46.739678+00:00
-- url     : https://prove2.me/theorems/2268cf3e-7679-570e-914f-6e7dd5c4d3b2
-- title:
--   P5: thm PActual Of NFZ
-- statement:
--   The P5 construction uses the thm PActual Of NFZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerClassesOfPartsC.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerClassesOfPartsC.lean#L34-L35

import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_7a.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfParts
import Definitions.hex_8f.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopDensNonnegOfKappa
import Definitions.hex_c0.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SignedCoordinateEqSignSmul
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_c0.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd

theorem Formalism.FourierDecayAlt.P5.thmPActualOfNFZ (hNF : NormalFormActual) (hZS : NF.ActualZetaSmooth) (hAn : HerAnalyticCAll) : ThmPActual := by sorry
