-- Prove2me | Theorems.hex_24.hex_44.Thm_DiscreteGroups_sglob_DzType_Rt_serLoc_of_tiesLe
-- name    : DiscreteGroups.sglob.DzType.Rt.serLoc_of_tiesLe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:13:43.494812+00:00
-- url     : https://prove2.me/theorems/24441eef-fee8-5b2f-a441-d4f05c3e5724
-- title:
--   Rt: ser Loc of ties Le
-- statement:
--   The Rt construction uses the ser Loc of ties Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SerLocOfTiesLe.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SerLocOfTiesLe.lean#L30-L37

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

theorem DiscreteGroups.sglob.DzType.Rt.serLoc_of_tiesLe (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) (rc : Corr D) (hG : Green)
    (hL : LabTie D L) (hU : IneUnr D) (hC : LocComp D rc)
    (h1 : ∀ k v, TameGen.SupportCompat (fun a => D.naut.inePol a (D.ntypes.tg k v))
      (fun π : GLRep _ => rc k v π.1 π.2))
    (h2 : ∀ k, TameGen.DepthZeroCuspidal (D.host.g k))
    (h3 : ∀ k v, TameParamLe D.R.nV (L k) (fun a => D.naut.inePol a (D.ntypes.tg k v))
      (fun π : GLRep _ => rc k v π.1 π.2)) : SerLoc D := by sorry
