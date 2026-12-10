-- Prove2me | solution 1 for QuantumImmunology.T22_mub_stealth_strictly_subunit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:34:49.645383+00:00
-- url     : https://prove2.me/submissions/b6e7f3d9-7f57-4f4d-ae11-7b9ff2e87fe1

import Mathlib.Tactic

theorem solution (alpha g d : Int)
    (hg : 0 < g) (hd : 2 ≤ d) :
    let Q1 := d * alpha - d * (alpha - g) - g
    Q1 = (d - 1) * g ∧ 0 < Q1 := by
  intro Q1
  constructor
  · simp only [Q1]; ring
  · simp only [Q1]; nlinarith
