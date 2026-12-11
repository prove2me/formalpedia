-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T22_substrate_induced_bursting_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:01:58.975985+00:00
-- url     : https://prove2.me/submissions/cecbd877-79c7-4fcb-bf84-b57630f50a8b

import Mathlib

theorem solution :
    (149 < 169) ∧ (13 * 13 = 169) ∧ (169 - 20 = 149) ∧
    ((6 * (1 * 3 + (1 - 2) * 4) + 1 * (1 + 1 + 4) : Int) = 0) ∧
    (21313 > 21025) ∧ (145 * 145 = 21025) ∧ (21025 + 288 = 21313) := by norm_num
