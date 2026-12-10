-- Prove2me | solution 1 for QuantumImmunology.sos_mimicry_aux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:23:54.033649+00:00
-- url     : https://prove2.me/submissions/3b741542-30ba-41fb-ac9d-abc7d2fa23ce

import Mathlib.Tactic

theorem solution (D t : Int) :
    (D - t) * (D - t) - D * (D - 2 * t) = t * t := by ring
