-- Prove2me | Theorems.hex_20.hex_ae.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX__c__c_53b3eb338193
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX__c__c_53b3eb338193
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:34.821548+00:00
-- url     : https://prove2.me/theorems/20aee6e8-8f9c-5eef-8091-a715cb6ef33a
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX  c  c 53b3eb338193: P2 M Formalism L2 SG Pf Nc Real JX  c  c 53b3eb338193
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX  c  c 53b3eb338193 construction uses the P2 M Formalism L2 SG Pf Nc Real JX  c  c 53b3eb338193 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CMeasSbox.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CMeasSbox.lean#L51-L60

import Mathlib
import Definitions.hex_8e.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCC
import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CMeasSbox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} [Fintype ι] {r k : ℕ}

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX__c__c_53b3eb338193 (y : ι × LsNc5.CIdx r k → ℝ) : Φc (Ψc y) = y := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«Φc_Ψc» := P2M_Formalism_L2_SG_Pf_NcReal_JX__c__c_53b3eb338193
