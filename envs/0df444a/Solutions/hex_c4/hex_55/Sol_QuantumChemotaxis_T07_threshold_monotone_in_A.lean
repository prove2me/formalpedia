-- Prove2me | solution 1 for QuantumChemotaxis.T07_threshold_monotone_in_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:58:21.524678+00:00
-- url     : https://prove2.me/submissions/c742276a-722d-458c-b45c-e4b65f92a22a

import Mathlib

theorem solution (A1 A2 : Int) (h : A1 < A2) :
    A1 * (3 * A2 + 2) < A2 * (3 * A1 + 2) := by nlinarith
