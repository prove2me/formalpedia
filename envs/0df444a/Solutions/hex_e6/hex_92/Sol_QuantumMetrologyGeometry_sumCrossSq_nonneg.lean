-- Prove2me | solution 1 for QuantumMetrologyGeometry.sumCrossSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:26:02.526027+00:00
-- url     : https://prove2.me/submissions/2d653506-690f-4eb6-911f-49999a28beba

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_60.hex_09.Thm_QuantumMetrologyGeometry_int_mul_self_nonneg

open QuantumMetrologyGeometry

theorem solution (a b : Int) : ∀ l : List (Int × Int), 0 ≤ sumCrossSq a b l
  | [] => by simp [sumCrossSq]
  | (c, d) :: rest => by
      simp only [sumCrossSq]
      have h1 := int_mul_self_nonneg (a * d - b * c)
      have h2 := solution a b rest
      omega
