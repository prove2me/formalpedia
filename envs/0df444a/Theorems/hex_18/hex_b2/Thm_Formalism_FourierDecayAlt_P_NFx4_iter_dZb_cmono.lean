-- Prove2me | Theorems.hex_18.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx4_iter_dZb_cmono
-- name    : Formalism.FourierDecayAlt.P.NFx4.iter_dZb_cmono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:38:11.391055+00:00
-- url     : https://prove2.me/theorems/18b2cdcd-0623-4a28-be48-09dab4cd8afe
-- title:
--   NFx4: iter d Zb cmono
-- statement:
--   The NFx4 construction uses the iter d Zb cmono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L269-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L269-L278

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}

theorem Formalism.FourierDecayAlt.P.NFx4.iter_dZb_cmono (ζ0 c : ℂ) (j l b : ℕ) :
    dZb^[b] (fun x => c * mono ζ0 j l x) = fun w => (c * (l.descFactorial b : ℂ)) * mono ζ0 j (l - b) w := by sorry
