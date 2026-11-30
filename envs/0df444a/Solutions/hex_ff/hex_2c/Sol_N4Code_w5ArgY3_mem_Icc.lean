-- Prove2me | solution 1 for N4Code.w5ArgY3_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T01:20:10.298572+00:00
-- url     : https://prove2.me/submissions/7070e9a0-1a9e-4a18-ba5e-2107ab24dd0d

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

open N4Code

theorem solution {n : ℕ} (C : Code n) (w3 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (hw3 : w3 ≤ count C 3) :
    w5ArgY3 C w3 ∈ Finset.Icc 0 (count C 5) := by
  refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
  unfold w5ArgY3
  obtain ⟨u, hu⟩ := (Nat.even_sub h35).2 hpar53
  omega
