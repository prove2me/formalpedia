-- Prove2me | Theorems.hex_20.hex_c3.Thm_GlobalTheory_Mem_Top_Bl_IsGoodE_isGood
-- name    : GlobalTheory.Mem.Top.Bl.IsGoodE.isGood
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:13.504272+00:00
-- url     : https://prove2.me/theorems/20c337fa-d8a4-5b45-903e-e5bc5a91d754
-- title:
--   Is Good E: is Good
-- statement:
--   The Is Good E construction uses the is Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaChr.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaChr.lean#L96-L97

import Mathlib
import Definitions.hex_ed.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RatInEig
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_14.hex_06.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_See
import Definitions.hex_ff.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DsigEq
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d4.hex_c3.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_isGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {hL : GlobalTheory.Published.LocalLanglandsGL}
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem GlobalTheory.Mem.Top.Bl.IsGoodE.isGood {𝒮 : Slots} (K X f T c) (h : IsGoodE 𝒮 K X f T c) : IsGood 𝒮 K X f T c := by sorry
