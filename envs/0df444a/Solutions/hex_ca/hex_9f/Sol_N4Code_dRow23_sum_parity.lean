-- Prove2me | solution 1 for N4Code.dRow23_sum_parity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:22.081564+00:00
-- url     : https://prove2.me/submissions/237dd31b-9143-4b8a-aab4-657d5458ee23

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_af.hex_cb.Thm_N4Code_dRow23_sum_decomp

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (y : Word n) :
    Even (dRow C 2 y + dRow C 3 y) ↔ Even (hammingDist (row2 C) (row3 C)) := by
  constructor
  · intro heven
    rcases heven with ⟨m, hm⟩
    rcases dRow23_sum_decomp C y with ⟨K, hK⟩
    have hle : K ≤ m := by
      have hd2 : hammingDist (row2 C) (row3 C) + 2 * K = 2 * m := by
        rw [← hK, hm]
        omega
      omega
    refine ⟨m - K, ?_⟩
    omega
  · intro heven
    rcases heven with ⟨m, hm⟩
    rcases dRow23_sum_decomp C y with ⟨K, hK⟩
    refine ⟨m + K, ?_⟩
    rw [hK, hm]
    omega
end N4Code
