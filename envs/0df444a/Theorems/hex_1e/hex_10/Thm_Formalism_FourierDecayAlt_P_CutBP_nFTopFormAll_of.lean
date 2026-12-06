-- Prove2me | Theorems.hex_1e.hex_10.Thm_Formalism_FourierDecayAlt_P_CutBP_nFTopFormAll_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nFTopFormAll_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:20:49.260886+00:00
-- url     : https://prove2.me/theorems/1e108dd7-f8cf-5ab5-ab31-353f9bfc6476
-- title:
--   Cut BP: n FTop Form All of
-- statement:
--   The Cut BP construction uses the n FTop Form All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopForm.lean#L219-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopForm.lean#L219-L253

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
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

theorem Formalism.FourierDecayAlt.P.CutBP.nFTopFormAll_of (hMeas : TopDMeasCpt) (hApx : NFApxDomAll) : NFTopFormAll := by sorry
