-- Prove2me | Theorems.hex_44.hex_df.Thm_DiscreteGroups_sglob_DzType_Rt_labParamLe_of
-- name    : DiscreteGroups.sglob.DzType.Rt.labParamLe_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:11.679225+00:00
-- url     : https://prove2.me/theorems/44df2f04-4594-558c-9503-05e3ba5df339
-- title:
--   Rt: lab Param Le of
-- statement:
--   The Rt construction uses the lab Param Le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SerLocOfTiesLe.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SerLocOfTiesLe.lean#L15-L23

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_f1.hex_2b.Def_Development_DiscreteGroups_GlobalIrreducibility_IneEqOfHasGreenLe
import Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
import Definitions.hex_11.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_SerLocOfTiesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.TypeLeaf GlobalTheory.SerSys GlobalTheory.SerSys.Bridge
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.Bridge.factT

theorem DiscreteGroups.sglob.DzType.Rt.labParamLe_of (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) (rc : Corr D) (hG : Green)
    (h1 : ∀ k v, TameGen.SupportCompat (fun a => D.naut.inePol a (D.ntypes.tg k v))
      (fun π : GLRep _ => rc k v π.1 π.2))
    (h2 : ∀ k, TameGen.DepthZeroCuspidal (D.host.g k))
    (h3 : ∀ k v, TameParamLe D.R.nV (L k) (fun a => D.naut.inePol a (D.ntypes.tg k v))
      (fun π : GLRep _ => rc k v π.1 π.2)) :
    LabParamLe D.R.nV D L rc := by sorry
