-- Prove2me | solution 1 for O3.admissible_log_overhead_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:22.957499+00:00
-- url     : https://prove2.me/submissions/b2bc8491-027b-43f5-a469-b3450b0f4580

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    1 ≤ Real.log (Real.exp 1 + P.L / P.M0) := by
  have hx : 0 < P.L / P.M0 := div_pos P.L_pos P.secant.2.2.2
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log (Real.exp 1 + P.L / P.M0) :=
      Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
        (add_pos (Real.exp_pos 1) hx) (by linarith)
end O3
