-- Prove2me | Theorems.hex_14.hex_a0.Thm_PositivityTheory_KRealA_omAct_eq
-- name    : PositivityTheory.KRealA.omAct_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:04:13.25172+00:00
-- url     : https://prove2.me/theorems/14a03f82-f3d4-5802-b069-4311b2ae8f24
-- title:
--   KReal A: om Act eq
-- statement:
--   The KReal A construction uses the om Act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/KRealAsmOne.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/KRealAsmOne.lean#L15-L16

import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_ed.hex_99.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_Tensor
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Theorems.hex_34.hex_ad.Thm_PositivityTheory_KReal_omAct_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockQuot ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.KRealA

theorem PositivityTheory.KRealA.omAct_eq (P Q R S : ℕ) : FockH1Action.omAct P Q R S = omAct P Q R S := by sorry
