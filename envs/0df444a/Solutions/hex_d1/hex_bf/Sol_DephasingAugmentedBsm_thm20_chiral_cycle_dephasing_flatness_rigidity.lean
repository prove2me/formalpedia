-- Prove2me | solution 1 for DephasingAugmentedBsm.thm20_chiral_cycle_dephasing_flatness_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:09:11.006152+00:00
-- url     : https://prove2.me/submissions/f0299e32-1309-4e4b-9041-78c06ac37bae

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_7d.hex_46.Thm_DephasingAugmentedBsm_int_mul_nonneg

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let Scl : Mat2 := { a11 := p * q, a12sq := (p * q) ^ 2, a22 := p * q }
    Scl.det = 0 ∧ 0 ≤ Scl.tr := by
  have hpq : 0 ≤ p * q := int_mul_nonneg hp hq
  refine ⟨?_, ?_⟩
  · unfold Mat2.det; grind
  · unfold Mat2.tr; dsimp only; omega
