-- Prove2me | Theorems.hex_1c.hex_a4.Thm_GlobalTheory_PlugPt_side_upd_ties_rays
-- name    : GlobalTheory.PlugPt.side_upd_ties_rays
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:49:08.356638+00:00
-- url     : https://prove2.me/theorems/1ca438ef-ab61-55b1-bd2d-dbc6d48de739
-- title:
--   Plug Pt: side upd ties rays
-- statement:
--   The Plug Pt construction uses the side upd ties rays property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SeriesUpdatePreservesParamFreeConditionsRayField.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SeriesUpdatePreservesParamFreeConditionsRayField.lean#L11-L25

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_3d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicThetaSeriesComparisonIndepScalarsErrorsStatement
import Definitions.hex_29.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParamFreeConditionsRayField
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
open GlobalTheory GlobalTheory.PlugPt
set_option maxHeartbeats 1000000

theorem GlobalTheory.PlugPt.side_upd_ties_rays : ∀ (D : D7) (nch : NChoice D) (s : Side D nch) (EX : ErrX D) (xd : ThData D) kap lam err,
    (s.Ties EX xd → (s.upd kap lam err).Ties EX xd) ∧ (s.Rays → (s.upd kap lam err).Rays) := by sorry
