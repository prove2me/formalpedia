-- Prove2me | Theorems.hex_40.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutBP_nfTopIdAllS_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfTopIdAllS_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:57:31.84661+00:00
-- url     : https://prove2.me/theorems/40e76d1d-b9fe-5a8c-b397-e84b64eca974
-- title:
--   Cut BP: nf Top Id All S of
-- statement:
--   The Cut BP construction uses the nf Top Id All S of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFFormIdS.lean#L167-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFFormIdS.lean#L167-L232

import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_f4.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFFormIdS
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.nfTopIdAllS_of (hA : P5.ThmPActual) (h3 : NFTopDomAllS) (s1 : NFPolFormAllS) (s2 : NFPairPtwAll)
    (s4 : NFBetaLimAll) : NFTopIdAllS := by sorry
