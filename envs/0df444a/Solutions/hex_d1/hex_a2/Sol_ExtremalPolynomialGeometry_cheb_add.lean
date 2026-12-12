-- Prove2me | solution 1 for ExtremalPolynomialGeometry.cheb_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:42:02.085192+00:00
-- url     : https://prove2.me/submissions/efaf4ac9-4070-4a43-a4b2-30b810647cb9

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_98.hex_40.Thm_ExtremalPolynomialGeometry_chebU0_rec
import Theorems.hex_04.hex_06.Thm_ExtremalPolynomialGeometry_cheb_step1

open ExtremalPolynomialGeometry

theorem solution (x : Int) (a : Nat) :
    ∀ k : Nat,
      chebT (a + k) x = chebT a x * chebT k x - (1 - x ^ 2) * chebU0 a x * chebU0 k x ∧
      chebU0 (a + k) x = chebT a x * chebU0 k x + chebU0 a x * chebT k x
  | 0 => by
    have hT0 : chebT 0 x = 1 := rfl
    have hU0 : chebU0 0 x = 0 := rfl
    rw [Nat.add_zero, hT0, hU0]
    exact ⟨by grind, by grind⟩
  | 1 => by
    have h := cheb_step1 x a
    have hT1 : chebT 1 x = x := rfl
    have hU1 : chebU0 1 x = 1 := rfl
    rw [hT1, hU1]
    exact ⟨by rw [h.1]; grind, by rw [h.2]; grind⟩
  | k + 2 => by
    have ih1 := solution x a (k + 1)
    have ih0 := solution x a k
    have hT_ak : chebT (a + (k + 2)) x = 2 * x * chebT (a + (k + 1)) x - chebT (a + k) x := by
      have : a + (k + 2) = (a + k) + 2 := by omega
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [this, h1]; rfl
    have hU_ak : chebU0 (a + (k + 2)) x = 2 * x * chebU0 (a + (k + 1)) x - chebU0 (a + k) x := by
      have : a + (k + 2) = (a + k) + 2 := by omega
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [this, h1]; exact chebU0_rec x (a + k)
    have hTk : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
    have hUk : chebU0 (k + 2) x = 2 * x * chebU0 (k + 1) x - chebU0 k x := chebU0_rec x k
    constructor
    · rw [hT_ak, ih1.1, ih0.1, hTk, hUk]; grind
    · rw [hU_ak, ih1.2, ih0.2, hTk, hUk]; grind
