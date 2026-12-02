-- Prove2me | solution 1 for PPN.ppn_metric_gr_spatial_mixed
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-12-01T12:53:26.992516+00:00
-- url     : https://prove2.me/submissions/58e16563-fd81-4bea-9bc2-71fd9f538531

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

theorem solution (U V W wU wjUij : ℝ) (i j : Fin 3) :
    PPN.gij PPN.grPPN U i j = (1 + 2 * U) * PPN.delta3 i j
      ∧ PPN.g0i PPN.grPPN V W wU wjUij
        = -(7 / 2 : ℝ) * V - (1 / 2 : ℝ) * W := by
  constructor
  · simp [PPN.gij, PPN.grPPN]
  · norm_num [PPN.g0i, PPN.grPPN, PPN.alpha1, PPN.alpha2, PPN.zeta1, PPN.zeta2, PPN.xi]
