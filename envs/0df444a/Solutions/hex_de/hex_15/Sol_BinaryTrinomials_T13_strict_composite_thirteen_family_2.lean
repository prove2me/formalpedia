-- Prove2me | solution 2 for BinaryTrinomials.T13_strict_composite_thirteen_family
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:13:37.520033+00:00
-- url     : https://prove2.me/submissions/0fbfe2b9-f877-4728-87bf-6c2728ca6c5f

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_8f.hex_97.Thm_BinaryTrinomials_T10_thirteen_divides_M_6t_plus_5
import Theorems.hex_a1.hex_a8.Thm_BinaryTrinomials_pow4_mono_le

open BinaryTrinomials

theorem solution (t : Nat) :
    13 < M_mod (6 * t + 5) ∧ M_mod (6 * t + 5) % 13 = 0 := by
  refine ⟨?_, T10_thirteen_divides_M_6t_plus_5 t⟩
  have hle : 5 ≤ 6 * t + 5 := by omega
  have hp := pow4_mono_le 5 (6 * t + 5) hle
  have h5 : pow4 5 = 1024 := rfl
  unfold M_mod
  omega
