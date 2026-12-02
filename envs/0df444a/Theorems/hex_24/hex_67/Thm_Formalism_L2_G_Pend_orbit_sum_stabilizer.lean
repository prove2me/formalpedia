-- Prove2me | Theorems.hex_24.hex_67.Thm_Formalism_L2_G_Pend_orbit_sum_stabilizer
-- name    : Formalism.L2.G.Pend.orbit_sum_stabilizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:35:37.36657+00:00
-- url     : https://prove2.me/theorems/2467f7da-c502-5550-aded-f8c8a8783f80
-- title:
--   Pend: orbit sum stabilizer
-- statement:
--   The Pend construction uses the orbit sum stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L41-L65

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
include h1 hm

theorem Formalism.L2.G.Pend.orbit_sum_stabilizer (b0 : A) (B : Finset A) (f : A → K) (T : Finset Γ) (hT : ∀ γ, γ ∈ T ↔ sm γ b0 ∈ B) :
    ∑ γ ∈ T, f (sm γ b0) =
      (Nat.card {γ : Γ // sm γ b0 = b0} : K) * ∑ b ∈ B.filter (fun b => ∃ γ, b = sm γ b0), f b := by sorry
