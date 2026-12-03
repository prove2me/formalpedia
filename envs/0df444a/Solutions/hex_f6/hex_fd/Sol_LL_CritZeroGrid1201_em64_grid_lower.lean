-- Prove2me | solution 1 for LL_CritZeroGrid1201.em64_grid_lower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T00:46:27.707716+00:00
-- url     : https://prove2.me/submissions/777eb627-9c66-4b44-a755-54288f732090
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9a.hex_46.Def_LL_CritZeroGrid1201_EMApprox
import Theorems.hex_55.hex_eb.Thm_LL_CritZeroGrid1201_primitive_mod13_values
import Theorems.hex_07.hex_ca.Thm_LL_CritZeroGrid1201_explicit_em64_grid_lower

open LL_CritZeroGrid1201

theorem solution (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    11 / 1000 ≤ ‖gridEM χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  letI : Fact (1 < (13 : ℕ)) := ⟨by decide⟩
  obtain ⟨m, hm, hm', hχm⟩ := primitive_mod13_values χ hχ
  let logTable : List ℕ := [0, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6]
  have htable (a : ℕ) (ha : a ∈ Finset.Icc (1 : ℕ) 12) :
      (2 : ZMod 13) ^ logTable[a]! = (a : ZMod 13) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> decide
  have hzero : χ ((13 : ℕ) : ZMod 13) = 0 := by
    rw [show ((13 : ℕ) : ZMod 13) = 0 by decide, MulChar.map_zero]
  have hrange : Finset.Icc (1 : ℕ) 13 = insert 13 (Finset.Icc 1 12) := by decide
  unfold gridEM
  rw [hrange, Finset.sum_insert (by decide : 13 ∉ Finset.Icc (1 : ℕ) 12),
    hzero, zero_mul, zero_add]
  convert explicit_em64_grid_lower m k hm hm' hk using 1
  congr 2
  apply Finset.sum_congr rfl
  intro a ha
  have hw := hχm logTable[a]!
  rw [htable a ha] at hw
  rw [hw]
