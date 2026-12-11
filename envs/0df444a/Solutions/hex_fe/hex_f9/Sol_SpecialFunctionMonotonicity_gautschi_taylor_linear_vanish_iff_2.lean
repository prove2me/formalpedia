-- Prove2me | solution 2 for SpecialFunctionMonotonicity.gautschi_taylor_linear_vanish_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:00:27.865109+00:00
-- url     : https://prove2.me/submissions/4c75a7dc-2df6-4a72-b2ff-fe7cd23c1b62

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (p d a : Int) (hp : 0 < p) (hpd : p < d) :
    (0 ≤ (d - p) * (p - 2 * a) ↔ 2 * a ≤ p) ∧
    ((d - p) * (p - 2 * a) = 0 ↔ 2 * a = p) ∧
    (0 < (d - p) * p) := by
  have hdp : 0 < d - p := by omega
  refine ⟨?_, ?_, Int.mul_pos hdp hp⟩
  · constructor
    · intro h
      by_cases hle : 2 * a ≤ p
      · exact hle
      · have hneg : 0 < (d - p) * (2 * a - p) := Int.mul_pos hdp (by omega)
        have hrew : (d - p) * (p - 2 * a) = -((d - p) * (2 * a - p)) := by grind
        omega
    · intro h
      exact Int.mul_nonneg (by omega) (by omega)
  · constructor
    · intro h
      by_cases heq : 2 * a = p
      · exact heq
      · by_cases hlt : 2 * a < p
        · have : 0 < (d - p) * (p - 2 * a) := Int.mul_pos hdp (by omega)
          omega
        · have : 0 < (d - p) * (2 * a - p) := Int.mul_pos hdp (by omega)
          have hrew : (d - p) * (p - 2 * a) = -((d - p) * (2 * a - p)) := by grind
          omega
    · intro h
      have : p - 2 * a = 0 := by omega
      rw [this]; grind
