-- Prove2me | solution 1 for QDeformedDiscreteRicci.hermitian_excess_f_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:11:38.26306+00:00
-- url     : https://prove2.me/submissions/79a3667c-48a3-4de3-bd3c-39049b63b860

import Theorems.hex_42.hex_ed.Thm_QDeformedDiscreteRicci_hermitian_excess_and_einstein

open QDeformedDiscreteRicci

theorem solution (q K : Int) (hq : 2 ≤ q) (hK : 2 ≤ K) :
    0 < K * (q - 2) * (q + 1) + 2 := by
  have h := (hermitian_excess_and_einstein q K hq hK).1
  omega
