-- Prove2me | solution 1 for DualChowExtensions.wd_four_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:08.704148+00:00
-- url     : https://prove2.me/submissions/7b7dec9a-784b-4e21-9eef-ae09027b9bb7

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open DualChowExtensions

theorem solution (Ψj ψj Ψjp ψjp Pj T : Int) :
    (Ψjp + Pj + ψj) * (Ψj + (Ψjp - ψjp) + T) - (Ψj + Pj) * (Ψjp + T)
    = (Ψjp * Ψjp - (Ψj - Ψjp) * T)
      + (ψj * (Ψj + (Ψjp - ψjp) + T) - Ψjp * ψjp)
      + Pj * (Ψj - ψjp) := by ring
