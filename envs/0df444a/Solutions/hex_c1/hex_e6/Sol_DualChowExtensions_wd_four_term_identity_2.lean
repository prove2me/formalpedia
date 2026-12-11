-- Prove2me | solution 2 for DualChowExtensions.wd_four_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:16:02.071509+00:00
-- url     : https://prove2.me/submissions/b45fffae-92d0-45ff-9497-36f0bffecf85

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (Ψj ψj Ψjp ψjp Pj T : Int) :
    (Ψjp + Pj + ψj) * (Ψj + (Ψjp - ψjp) + T) - (Ψj + Pj) * (Ψjp + T)
    = (Ψjp * Ψjp - (Ψj - Ψjp) * T)
      + (ψj * (Ψj + (Ψjp - ψjp) + T) - Ψjp * ψjp)
      + Pj * (Ψj - ψjp) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have c1 : Ψjp * Ψj = Ψj * Ψjp := Int.mul_comm _ _
  rw [c1]
  omega
