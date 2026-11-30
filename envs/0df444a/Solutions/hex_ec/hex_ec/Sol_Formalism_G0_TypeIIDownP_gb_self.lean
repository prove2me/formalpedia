-- Prove2me | solution 1 for Formalism.G0.TypeIIDownP.gb_self
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:44:55.56391+00:00
-- url     : https://prove2.me/submissions/d89fc332-fb10-49b5-af06-60e88c580362

import Definitions.hex_f6.hex_6a.Def_Formalism_SubspaceCounting_StatementB
import Definitions.hex_fc.hex_a3.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_QVandermonde
import Definitions.hex_7c.hex_3d.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_SubspaceCount
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Theorems.hex_11.hex_4f.Thm_Formalism_G0_QVandermondeP_gb_eq_zero
import Theorems.hex_c3.hex_64.Thm_Formalism_G0_QVandermondeP_gb_succ_succ
import Theorems.hex_ef.hex_2a.Thm_Formalism_G0_SubspaceCountP_gb_eq_zero
import Theorems.hex_88.hex_fa.Thm_Formalism_G0_SubspaceCountP_gb_succ_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.G0
open Formalism.G0.TypeIIDownP
open QVandermondeP
namespace Formalism.G0.TypeIIDownP
theorem _root_.solution (q : ℕ) : ∀ n : ℕ, gaussBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [gb_succ_succ, solution q n, gb_eq_zero q n (n + 1) (by omega)]
    simp
end Formalism.G0.TypeIIDownP
