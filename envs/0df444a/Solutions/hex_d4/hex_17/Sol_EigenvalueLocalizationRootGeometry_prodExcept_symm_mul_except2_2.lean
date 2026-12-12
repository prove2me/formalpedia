-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.prodExcept_symm_mul_except2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:10:18.814602+00:00
-- url     : https://prove2.me/submissions/a9545bf7-71b9-4872-91e4-7db4ec1cbf5e

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_c4.hex_e5.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_except_lt
import Theorems.hex_44.hex_83.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_mul_except
import Theorems.hex_95.hex_01.Thm_EigenvalueLocalizationRootGeometry_prodExcept_eq_except2_lt

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x j n = x i * prodExcept2 x i j n
  | 0, _, h => by omega
  | r + 1, hi1, hjr => by
    rw [prodExcept, prodExcept2]
    by_cases hjeq : r + 1 = j
    · subst hjeq
      have hpe_lt : prodExcept x (r + 1) r = prod1 x r := (prod1_eq_except_lt x (r + 1) r (by omega)).symm
      have hpe_i := prod1_eq_mul_except x i r hi1 (by omega)
      have hrest := prodExcept_eq_except2_lt x i (r + 1) r (by omega)
      simp only [or_true, ↓reduceIte, hpe_lt, hpe_i, hrest]; grind
    · have ih := solution x i j hij r hi1 (by omega)
      have hni : r + 1 ≠ i := by omega
      simp only [hjeq, hni, or_self, ↓reduceIte, ih]; grind
