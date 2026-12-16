-- Prove2me | Theorems.hex_33.hex_b6.Thm_GlobalTheory_T_adelicThetaSeriesComparison_indep_scalars_errors
-- name    : GlobalTheory.T.adelicThetaSeriesComparison_indep_scalars_errors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:26:48.851579+00:00
-- url     : https://prove2.me/theorems/33b6abef-ad25-525a-ad20-a711f0b201b4
-- title:
--   T: adelic Theta Series Comparison indep scalars errors
-- statement:
--   The T construction uses the adelic Theta Series Comparison indep scalars errors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/AdelicThetaSeriesComparisonIndepScalarsErrorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/AdelicThetaSeriesComparisonIndepScalarsErrorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_20.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicThetaSeriesComparisonIndepScalarsErrors
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_3d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicThetaSeriesComparisonIndepScalarsErrorsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicThetaSeriesComparison_indep_scalars_errors : ∀ (D : D7) (nch : NChoice D) (s : Side D nch) kap lam err, Nonempty (GlobalTheory.SeriesTie.ExportTie s.YS s.v₀) → Nonempty (GlobalTheory.SeriesTie.ExportTie (s.upd kap lam err).YS (s.upd kap lam err).v₀) := by sorry
