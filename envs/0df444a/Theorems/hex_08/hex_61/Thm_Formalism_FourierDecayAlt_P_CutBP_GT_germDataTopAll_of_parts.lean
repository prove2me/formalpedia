-- Prove2me | Theorems.hex_08.hex_61.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_germDataTopAll_of_parts
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.germDataTopAll_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:54:06.533627+00:00
-- url     : https://prove2.me/theorems/086185dd-c160-5a83-8892-2fdfb13bc301
-- title:
--   GT: germ Data Top All of parts
-- statement:
--   The GT construction uses the germ Data Top All of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopD.lean#L79-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopD.lean#L79-L221

import Definitions.hex_b0.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopVec
import Definitions.hex_f6.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfGram
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Definitions.hex_61.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.GT.germDataTopAll_of_parts (hTG : TopGram1) (hTC : TopCore1) (hFT : FibreTop) (hYC : YCont)
    (hMU : FieldMemU) (hSU : FieldSup) (hME : FieldMeas) (hLO : FieldLoc) : GermDataTopAll := by sorry
