-- Prove2me | Theorems.hex_13.hex_39.Thm_Formalism_L2_SG_Pf_Carrier_built_carrierOf
-- name    : Formalism.L2.SG.Pf.Carrier.built_carrierOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:29:44.312294+00:00
-- url     : https://prove2.me/theorems/1339cf3c-a91c-5375-b05f-d4a1ac68bd47
-- title:
--   Carrier: built carrier Of
-- statement:
--   The Carrier construction uses the built carrier Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierOf.lean#L119-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierOf.lean#L119-L131

import Mathlib
import Definitions.hex_7e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergy
import Definitions.hex_39.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierOf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
attribute [instance] CarrierIn.pN CarrierIn.pI CarrierIn.qN CarrierIn.qI CarrierIn.pF CarrierIn.qF
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.Carrier.built_carrierOf (I : CarrierIn X u u') (Mo : ModelsFor (sOf I))
    (hsg : ∀ v, I.sg v = Formalism.FourierDecayAlt.M.sgn (Formalism.FourierDecayAlt.D.parOf (sOf I) v) ((sOf I).l + 1))
    (hrest : Formalism.FourierDecayAlt.C6.IsCut0 I.χ ∧ ∀ v,
      Formalism.FourierDecayAlt.D.TowerNormalised (I.T v) ∧ Formalism.FourierDecayAlt.D.IsBaseFrame (I.T v).base (I.ν' v) (I.m₀ v) ∧
      Formalism.FourierDecayAlt.Q.IsPlace (Formalism.FourierDecayAlt.D.parOf (sOf I) v) (I.T v).base.z (I.T v).base.z' (I.T v).base.π (I.T v).base.π' ∧
      (∀ m : ℕ, Formalism.FourierDecayAlt.B.InCC I.A₀ m (I.fc v)) ∧
      ∀ Y : ℝ, ∀ g ∈ Formalism.FourierDecayAlt.B.GV I.G.k I.G.r, Formalism.FourierDecayAlt.Q.CV I.G.k I.G.r (Y : ℂ) (I.fc v) g =
        (((sOf I).P v Y : ℝ) : ℂ) • I.fc v g) :
    (CarrierOf I Mo).Built := by sorry
