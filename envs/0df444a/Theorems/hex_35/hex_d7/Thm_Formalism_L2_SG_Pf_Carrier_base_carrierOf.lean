-- Prove2me | Theorems.hex_35.hex_d7.Thm_Formalism_L2_SG_Pf_Carrier_base_carrierOf
-- name    : Formalism.L2.SG.Pf.Carrier.base_carrierOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:41:02.687457+00:00
-- url     : https://prove2.me/theorems/35d71952-8043-5c01-b1c4-e3ac7316755f
-- title:
--   Carrier: base carrier Of
-- statement:
--   The Carrier construction uses the base carrier Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTopOf.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTopOf.lean#L94-L104

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInOf
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_ec.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTopOf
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
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
open Formalism.L2.SG.RealObj
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {X} {u u' : D.what₂.Word}
open Matrix

theorem Formalism.L2.SG.Pf.Carrier.base_carrierOf (I : CarrierIn X u u') (Mo : ModelsFor (sOf I)) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (hQ : ∀ v, I.Q v * I.Qi v = 1) (hi : ∀ v, i0 v = i0' v)
    (hν : ∀ j, I.ν' j = I.Qi (I.τ j) *ᵥ X.wfr u' (I.τ j) (i0' (I.τ j)))
    (hm : ∀ j, I.m₀ j = Formalism.L2.SG.Pf.CarrierBase.m0Of X u u' (I.τ j) (I.Q (I.τ j)) (I.Qi (I.τ j))) :
    (CarrierOf I Mo).Base i0 i0' := by sorry
