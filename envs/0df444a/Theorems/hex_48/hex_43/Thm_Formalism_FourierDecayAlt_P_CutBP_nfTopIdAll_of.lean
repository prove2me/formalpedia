-- Prove2me | Theorems.hex_48.hex_43.Thm_Formalism_FourierDecayAlt_P_CutBP_nfTopIdAll_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfTopIdAll_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:21:31.76649+00:00
-- url     : https://prove2.me/theorems/4843d939-9fd9-5978-9f21-1c9dbc61b8d9
-- title:
--   Cut BP: nf Top Id All of
-- statement:
--   The Cut BP construction uses the nf Top Id All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L212-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFId.lean#L212-L277

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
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
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.nfTopIdAll_of (hA : P5.ThmPActual) (h3 : NFTopDomAll) (s1 : NFPolFormAll) (s2 : NFPairPtwAll)
    (s4 : NFBetaLimAll) : NFTopIdAll := by sorry
