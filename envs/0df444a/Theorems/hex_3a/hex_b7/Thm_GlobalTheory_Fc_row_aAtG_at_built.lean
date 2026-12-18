-- Prove2me | Theorems.hex_3a.hex_b7.Thm_GlobalTheory_Fc_row_aAtG_at_built
-- name    : GlobalTheory.Fc.row_aAtG_at_built
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:28:27.084632+00:00
-- url     : https://prove2.me/theorems/3ab71b85-a933-5ed3-bd41-5c7cb5a5654e
-- title:
--   Fc: row a At G at built
-- statement:
--   The Fc construction uses the row a At G at built property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowAAtGAtBuilt.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowAAtGAtBuilt.lean#L11-L19

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_52.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BuiltCHasPart
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeliveryAtBundlePointsOfTrueColumnsStatement
import Definitions.hex_f9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowFormsMatchPeriodMapOfFurtherPropertiesStatement
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowAAtGAtBuilt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Fc

theorem GlobalTheory.Fc.row_aAtG_at_built (𝒮 : Slots) (hR : 𝒮.Rx = RX) (Lk : LkT Bundle) :
    Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => AllBundlePointProperties.ArithmeticConditionAtBundlePoints S Lk := by sorry
