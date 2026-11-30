-- Prove2me | solution 1 for Formalism.CL.cotangentAtUnit_tangentBijection_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:19.2007+00:00
-- url     : https://prove2.me/submissions/9aeeb7de-a39c-424c-9ade-ff4276e9bbcb

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution (i k M : ℕ) (hk : k ≤ i) (hM : 0 < M) : i / M + k ≤ k / M + i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : k < M * (k / M + 1) := Nat.lt_mul_div_succ k hM
  have h2 : (k + d) / M < k / M + d + 1 := by
    rw [Nat.div_lt_iff_lt_mul hM]
    nlinarith
  omega
end Formalism.CL
