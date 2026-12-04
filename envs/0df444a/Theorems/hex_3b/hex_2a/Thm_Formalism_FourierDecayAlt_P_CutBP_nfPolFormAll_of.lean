-- Prove2me | Theorems.hex_3b.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAll_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:33:00.765586+00:00
-- url     : https://prove2.me/theorems/3b2a7239-7370-5d06-88c0-a8c8bb816b1f
-- title:
--   Cut BP: nf Pol Form All of
-- statement:
--   The Cut BP construction uses the nf Pol Form All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPol.lean#L57-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPol.lean#L57-L91

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of (s1 : NFPolQuadAll) (s2 : NFPairMidAll) (s3 : NFTopMidAll) : NFPolFormAll := by sorry
