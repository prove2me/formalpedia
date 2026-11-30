-- Prove2me | Theorems.hex_18.hex_82.Thm_GroundTheory_ProfCoh_sub_one_pow_prime_pow_eq_zero
-- name    : GroundTheory.ProfCoh.sub_one_pow_prime_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:09.503131+00:00
-- url     : https://prove2.me/theorems/18821100-68bf-540e-8369-a4a1c51d45a1
-- title:
--   Prof Coh: sub one pow prime pow eq zero
-- statement:
--   The Prof Coh construction uses the sub one pow prime pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L244-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L244-L246

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Type*} [AddCommGroup A] [Module k A]

theorem GroundTheory.ProfCoh.sub_one_pow_prime_pow_eq_zero {p : ℕ} [Fact p.Prime] (h : ∀ a : A, p • a = 0)
    (R : Module.End k A) (a : ℕ) (hR : R ^ (p ^ a) = 1) : (R - 1) ^ (p ^ a) = 0 := by sorry
