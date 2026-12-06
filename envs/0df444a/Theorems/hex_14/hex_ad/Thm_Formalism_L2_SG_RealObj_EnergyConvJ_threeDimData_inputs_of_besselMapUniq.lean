-- Prove2me | Theorems.hex_14.hex_ad.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_threeDimData_inputs_of_besselMapUniq
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.threeDimData_inputs_of_besselMapUniq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:39.781479+00:00
-- url     : https://prove2.me/theorems/14ad8c68-53a4-5948-bc0c-0dfb054a1c19
-- title:
--   Energy Conv J: three Dim Data inputs of bessel Map Uniq
-- statement:
--   The Energy Conv J construction uses the three Dim Data inputs of bessel Map Uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyJSZ.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyJSZ.lean#L13-L14

import Mathlib
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_54.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjInInfinityXOfG
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]

theorem Formalism.L2.SG.RealObj.EnergyConvJ.threeDimData_inputs_of_besselMapUniq (hJ : PI.BesselMapUniq.BesselMapUniq) : Formalism.FourierDecayAlt.ThreeDimData.Inputs := by sorry
