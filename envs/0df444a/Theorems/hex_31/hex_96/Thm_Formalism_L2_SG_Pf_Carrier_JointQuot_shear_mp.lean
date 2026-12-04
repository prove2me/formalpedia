-- Prove2me | Theorems.hex_31.hex_96.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_shear_mp
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.shear_mp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:41:22.532929+00:00
-- url     : https://prove2.me/theorems/31962a20-f305-596a-87a3-974b23454676
-- title:
--   Joint Quot: shear mp
-- statement:
--   The Joint Quot construction uses the shear mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L21-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L21-L63

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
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
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.shear_mp (i : ι) (ε : ℂ) (hε : MeasurePreserving (fun x : ℂ => ε * x) volume volume)
    (h : (ι → ℂ) → ℂ) (hm : Measurable h) (hi : ∀ c x, h (Function.update c i x) = h c) :
    MeasurePreserving (fun c : ι → ℂ => Function.update c i (ε * c i + h c)) volume volume := by sorry
