-- Prove2me | Theorems.hex_43.hex_ff.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub_of_coeff_near
-- name    : GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_of_coeff_near
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:12:14.205349+00:00
-- url     : https://prove2.me/theorems/43ff2254-03ec-4dc0-b269-4de5e3035234
-- title:
--   Teich Lift: prefix Le sub of coeff near
-- statement:
--   The Teich Lift construction uses the prefix Le sub of coeff near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L16-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L16-L89

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_of_coeff_near (n : ℕ) : ∀ {x x' : Γ} {B δ : ℝ}, 0 ≤ δ → δ ≤ B →
    T.PrefixLe x n B → T.PrefixLe x' n B → (∀ m ≤ n, ‖T.coeff x' m - T.coeff x m‖ ≤ δ) →
      T.PrefixLe (x' - x) n (B ^ (1 - coeffHolderExp p n) * δ ^ coeffHolderExp p n) := by sorry
