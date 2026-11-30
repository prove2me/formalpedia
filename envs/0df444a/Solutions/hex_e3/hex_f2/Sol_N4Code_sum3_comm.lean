-- Prove2me | solution 1 for N4Code.sum3_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:40:28.886567+00:00
-- url     : https://prove2.me/submissions/473205c8-3bfa-45a5-af71-a5e12e8aaa6c

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {s t u : Finset ℕ} (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, f a b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
end N4Code
