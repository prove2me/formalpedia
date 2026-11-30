-- Prove2me | solution 1 for N4Code.palomar_thm2_residue1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:32.897071+00:00
-- url     : https://prove2.me/submissions/a767d38f-08bd-4dc8-bc3f-cc946ef9a683

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_1e.hex_7e.Thm_N4Code_linear_opt_residue1


set_option autoImplicit true

namespace N4Code
theorem _root_.solution {k : ℕ} (hk : k ≥ 1) :
    (∀ D : N4Code.Code (k + 1 + k + k), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k k (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 2) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter (N4Code.linCode (k + 1) k k (by omega)) D) ∧
      (∀ D : N4Code.Code (k + 1 + k + k), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k k (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 2) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter
            (N4Code.linCode (k + 2) k (k - 1) (by omega)) D) := by
  exact N4Code.linear_opt_residue1 hk
end N4Code
