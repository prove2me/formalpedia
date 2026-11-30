-- Prove2me | solution 1 for Formalism.L2.G.Pend.blk_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:06.321382+00:00
-- url     : https://prove2.me/submissions/07b88170-9c6d-40da-aca2-0d48fa36052d

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (k1 t j i : ℕ) (h1 : k1 + 1 < i) (h2 : i ≤ NN k1 t (j + 1)) : (i - (k1 + 2)) / (t + 1) + 1 ≤ j + 1 := by
  have : (i - (k1 + 2)) / (t + 1) < j + 1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos t)]
    unfold NN at h2
    show i - (k1 + 2) < (j + 1) * (t + 1)
    omega
  omega
end Formalism.L2.G.Pend
