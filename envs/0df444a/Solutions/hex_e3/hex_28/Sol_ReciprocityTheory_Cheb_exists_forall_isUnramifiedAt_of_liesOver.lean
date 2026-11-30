-- Prove2me | solution 1 for ReciprocityTheory.Cheb.exists_forall_isUnramifiedAt_of_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:32.622182+00:00
-- url     : https://prove2.me/submissions/1af3b41d-205e-44e3-adac-d5d1f2e3a388

import Mathlib
import Definitions.hex_b9.hex_71.Def_ReciprocityTheory_Chebotarev_CyclotomicIrreducibleOfForallIsUnramifiedAt
import Theorems.hex_c2.hex_9e.Thm_ReciprocityTheory_Cheb_exists_forall_isUnramifiedAt
import Theorems.hex_d9.hex_9a.Thm_ReciprocityTheory_Cheb_natCast_mem_of_liesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Cheb
open Polynomial NumberField
namespace ReciprocityTheory.Cheb
theorem _root_.solution (K : Type*) [Field K] [NumberField K] :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ (P : Ideal (𝓞 K)) [P.IsPrime]
      [P.LiesOver (Ideal.span {(p : ℤ)})], Algebra.IsUnramifiedAt ℤ P := by
  obtain ⟨N, hN⟩ := exists_forall_isUnramifiedAt K
  exact ⟨N, fun p hp hpN P _ _ => hN p hp hpN P (natCast_mem_of_liesOver P)⟩
end ReciprocityTheory.Cheb
