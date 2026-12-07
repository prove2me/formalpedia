-- Prove2me | solution 2 for Formalism.L2.G.jW_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:31.722483+00:00
-- url     : https://prove2.me/submissions/64ca4de7-5e03-4967-940a-a057d64217ee

import Mathlib
import Definitions.hex_d9.hex_79.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExistsSqEqIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ) [NeZero n]
omit [NeZero n]
theorem solution : jW p n (p : WQ p n) = (p : W2 p n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
