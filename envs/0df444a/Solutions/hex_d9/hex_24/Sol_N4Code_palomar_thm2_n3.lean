-- Prove2me | solution 1 for N4Code.palomar_thm2_n3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:32.085502+00:00
-- url     : https://prove2.me/submissions/4a9162ce-d32f-4d3a-814e-543f102d25af

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_b9.hex_a5.Thm_N4Code_linear_opt_n3


set_option autoImplicit true

namespace N4Code
theorem _root_.solution :
    ∀ D : N4Code.Code 3, N4Code.IsLinear D →
      ¬ N4Code.Equivalent N4Code.CA D → ¬ N4Code.Equivalent (N4Code.linearCode 1 1 1) D →
      ¬ N4Code.Equivalent (N4Code.linearCode 1 2 0) D →
        N4Code.UniversalStrictBetter N4Code.CA D ∧
          N4Code.UniversalStrictBetter (N4Code.linearCode 1 1 1) D ∧
            N4Code.UniversalStrictBetter (N4Code.linearCode 1 2 0) D := by
  exact N4Code.linear_opt_n3
end N4Code
