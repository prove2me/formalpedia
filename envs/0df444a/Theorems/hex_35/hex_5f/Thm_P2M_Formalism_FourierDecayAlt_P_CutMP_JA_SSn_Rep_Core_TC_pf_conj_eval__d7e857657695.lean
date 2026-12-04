-- Prove2me | Theorems.hex_35.hex_5f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_pf_conj_eval__d7e857657695
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_pf_conj_eval__d7e857657695
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:48.370144+00:00
-- url     : https://prove2.me/theorems/355ff4f6-5a81-5107-9cb9-eec9f4a3b84f
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC pf conj eval  d7e857657695: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC pf conj eval  d7e857657695
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC pf conj eval  d7e857657695 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Rep Core TC pf conj eval  d7e857657695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepPolyFinish.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepPolyFinish.lean#L7-L12

import Definitions.hex_b7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConst
import Definitions.hex_37.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepPolyFinish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_pf_conj_eval__d7e857657695 (q : ℂ[X]) (x : ℝ) :
    (q.map (starRingEnd ℂ)).eval (x : ℂ) = starRingEnd ℂ (q.eval (x : ℂ)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Rep».«Core».«TC».«pf_conj_eval'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_pf_conj_eval__d7e857657695
