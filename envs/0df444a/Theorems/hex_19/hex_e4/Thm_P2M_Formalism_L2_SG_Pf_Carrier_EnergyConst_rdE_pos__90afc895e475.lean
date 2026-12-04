-- Prove2me | Theorems.hex_19.hex_e4.Thm_P2M_Formalism_L2_SG_Pf_Carrier_EnergyConst_rdE_pos__90afc895e475
-- name    : P2M_Formalism_L2_SG_Pf_Carrier_EnergyConst_rdE_pos__90afc895e475
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:07:13.550695+00:00
-- url     : https://prove2.me/theorems/19e4273a-4c37-534f-aae3-f430a1c781d0
-- title:
--   P2 M Formalism L2 SG Pf Carrier Energy Const rd E pos  90afc895e475: P2 M Formalism L2 SG Pf Carrier Energy Const rd E pos  90afc895e475
-- statement:
--   The P2 M Formalism L2 SG Pf Carrier Energy Const rd E pos  90afc895e475 construction uses the P2 M Formalism L2 SG Pf Carrier Energy Const rd E pos  90afc895e475 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyConst.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyConst.lean#L49-L53

import Mathlib
import Definitions.hex_62.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPf
import Definitions.hex_af.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyConst
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyConst
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}

theorem P2M_Formalism_L2_SG_Pf_Carrier_EnergyConst_rdE_pos__90afc895e475 : 0 < D.host.rdE := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«EnergyConst».«rdE_pos'» := P2M_Formalism_L2_SG_Pf_Carrier_EnergyConst_rdE_pos__90afc895e475
