-- Prove2me | Theorems.hex_09.hex_71.Thm_Formalism_L2_G_Pend_sum_orb
-- name    : Formalism.L2.G.Pend.sum_orb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:17:50.217224+00:00
-- url     : https://prove2.me/theorems/09717f20-e2e7-5550-8b85-47d1067718e2
-- title:
--   Pend: sum orb
-- statement:
--   The Pend construction uses the sum orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L67-L81

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
variable {Γ A K : Type} [Group Γ] [Field K] [CharZero K] (sm : Γ → A → A)
  (h1 : ∀ a, sm 1 a = a) (hm : ∀ γ γ' a, sm (γ * γ') a = sm γ (sm γ' a))

theorem Formalism.L2.G.Pend.sum_orb (S : A → Prop) (Rp : Finset A) (hex : ∀ a, S a → ∃! a0, a0 ∈ Rp ∧ ∃ γ, a = sm γ a0) (B : Finset A)
    (hB : ∀ b ∈ B, S b) (f : A → K) :
    ∑ b ∈ B, f b = ∑ b0 ∈ Rp, ∑ b ∈ B.filter (fun b => ∃ γ, b = sm γ b0), f b := by sorry
