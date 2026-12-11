-- Prove2me | solution 2 for QuantumImmunology.T22_mub_stealth_strictly_subunit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:57:14.628853+00:00
-- url     : https://prove2.me/submissions/d477acf8-cc66-4a42-9d30-4c74cc2da4b3

theorem solution (alpha g d : Int)
    (hg : 0 < g) (hd : 2 ≤ d) :
    let Q1 := d * alpha - d * (alpha - g) - g
    Q1 = (d - 1) * g ∧ 0 < Q1 := by
  dsimp only
  have hid : d * alpha - d * (alpha - g) - g = (d - 1) * g := by
    rw [Int.mul_sub, Int.sub_mul, Int.one_mul]; omega
  refine ⟨hid, ?_⟩
  rw [hid]
  exact Int.mul_pos (by omega) hg
