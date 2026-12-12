-- Prove2me | solution 1 for QuantumMarginalMonogamy.piecewise_P1_P2_purity_envelope_crossover
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:09:17.599283+00:00
-- url     : https://prove2.me/submissions/79cfff88-daea-4623-8aa6-3327bee3b735

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (d s P1 P2 : Int) (hd : 2 ≤ d)
    (hW2 : 0 ≤ s - 2 * d * P1 + d ^ 2 * P2)
    (hTsallis : 0 ≤ s - 2 * P1 + P2) :
    2 * d * P1 - s ≤ d ^ 2 * P2 ∧
    2 * P1 - s ≤ P2 ∧
    d ^ 2 * (2 * P1 - s) - (2 * d * P1 - s) = (d - 1) * (2 * d * P1 - (d + 1) * s) ∧
    (d ^ 2 * (2 * P1 - s) ≥ 2 * d * P1 - s ↔ 2 * d * P1 ≥ (d + 1) * s) := by
  have hid : d ^ 2 * (2 * P1 - s) - (2 * d * P1 - s) = (d - 1) * (2 * d * P1 - (d + 1) * s) := by
    grind
  refine ⟨by omega, by omega, hid, ?_⟩
  constructor
  · intro hge
    have hprod : 0 ≤ (d - 1) * (2 * d * P1 - (d + 1) * s) := by omega
    apply Classical.byContradiction
    intro hlt
    have hneg : 2 * d * P1 - (d + 1) * s < 0 := by omega
    have hpos : 0 < d - 1 := by omega
    have : (d - 1) * (2 * d * P1 - (d + 1) * s) < 0 := Int.mul_neg_of_pos_of_neg hpos hneg
    omega
  · intro hge
    have hm : 0 ≤ (d - 1) * (2 * d * P1 - (d + 1) * s) := Int.mul_nonneg (by omega) (by omega)
    omega
