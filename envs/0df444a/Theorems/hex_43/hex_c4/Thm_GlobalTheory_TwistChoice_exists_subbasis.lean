-- Prove2me | Theorems.hex_43.hex_c4.Thm_GlobalTheory_TwistChoice_exists_subbasis
-- name    : GlobalTheory.TwistChoice.exists_subbasis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:20.502871+00:00
-- url     : https://prove2.me/theorems/43c40a79-f198-56d3-8138-5c80ada28d85
-- title:
--   Twist Choice: exists subbasis
-- statement:
--   The Twist Choice construction uses the exists subbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCharDescent.lean#L11-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCharDescent.lean#L11-L75

import Mathlib
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open GlobalTheory GlobalTheory.TwistChoice

theorem GlobalTheory.TwistChoice.exists_subbasis (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (W ι : Type) [AddCommGroup W]
    [Module O W] (x : ι → W) (htf : ∀ (c : O) (w : W), c ≠ 0 → c • w = 0 → w = 0)
    (hfg : (Submodule.span O (Set.range x)).FG) :
    ∃ S : Finset ι, LinearIndependent O (fun a : S => x a) ∧
      Submodule.span O (x '' S) = Submodule.span O (Set.range x) := by sorry
