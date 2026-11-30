-- Prove2me | Theorems.hex_0f.hex_4b.Thm_GroundTheory_GroupCoh_tateAcyclic_res_of_sum_eq
-- name    : GroundTheory.GroupCoh.tateAcyclic_res_of_sum_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:15:06.64648+00:00
-- url     : https://prove2.me/theorems/0f4b6bec-4777-5365-bc76-926651cb73bc
-- title:
--   Group Coh: tate Acyclic res of sum eq
-- statement:
--   The Group Coh construction uses the tate Acyclic res of sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateGroupIso.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateGroupIso.lean#L43-L48

import Mathlib
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k H K : Type u} [CommRing k] [Group H] [Group K] [Fintype H] [Fintype K]
  (f : H →* K) (hf : Function.Bijective f)
include hf

theorem GroundTheory.GroupCoh.tateAcyclic_res_of_sum_eq (B : Rep.{u} k K) (φ : B.V →ₗ[k] B.V)
    (hφ : ∀ m : B, ∑ g : K, B.ρ g (φ (B.ρ g⁻¹ m)) = m) : TateAcyclic (res f B) := by sorry
