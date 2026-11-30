-- Prove2me | solution 2 for N4Code.w5ArgY3_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:23.264476+00:00
-- url     : https://prove2.me/submissions/a6334ff9-38a3-40d2-ac73-99d6d4b8afef

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w3 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (hw3 : w3 ≤ count C 3) :
    w5ArgY3 C w3 ∈ Finset.Icc 0 (count C 5) := by
  unfold w5ArgY3
  have hsub_even : Even (count C 5 - count C 3) := (Nat.even_sub h35).2 hpar53
  rcases hsub_even with ⟨k, hk⟩
  have hk2 : count C 5 - count C 3 = 2 * k := by omega
  have hdiv : (count C 5 - count C 3) / 2 = k := by
    rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
  rw [hdiv]
  simp [Finset.mem_Icc]
  omega
end N4Code
