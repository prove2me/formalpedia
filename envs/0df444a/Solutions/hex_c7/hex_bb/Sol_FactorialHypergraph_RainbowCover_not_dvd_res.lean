-- Prove2me | solution 1 for FactorialHypergraph.RainbowCover.not_dvd_res
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:54.610942+00:00
-- url     : https://prove2.me/submissions/65bcd3a5-3530-4f74-9dc0-6091a3c6c4d5

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_f8.hex_c5.Thm_FactorialHypergraph_mem_V
import Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
namespace FactorialHypergraph.RainbowCover
theorem _root_.solution (C : RainbowCover L) {q : ℕ} (hq : q ∈ C.Q) : ¬ (q ∣ C.res q) := by
  obtain ⟨k, hk⟩ := C.fiber_nonempty q hq
  rw [mem_fiber] at hk
  obtain ⟨hkV, hkmod⟩ := hk
  rw [mem_V] at hkV
  intro hdvd
  have hqk : q ∣ k.factorial := (Nat.modEq_zero_iff_dvd).mp
    (hkmod.trans ((Nat.modEq_zero_iff_dvd).mpr hdvd))
  have := (Nat.Prime.dvd_factorial (C.prime_mem q hq)).mp hqk
  have := C.lt_mem q hq
  omega
end FactorialHypergraph.RainbowCover
