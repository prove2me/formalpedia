-- Prove2me | solution 1 for Formalism.L2.G.Pend.isUnit_of_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:22:19.281243+00:00
-- url     : https://prove2.me/submissions/f6681855-d2d1-4d79-acde-0d885cd060d1

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_7c.hex_59.Thm_Formalism_L2_G_Pend_norm_wToC_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution {x : WW p} (h : ‖wToC p x‖ = 1) : IsUnit x := by
  by_contra hx
  have h1 : (p : WW p) ∣ x := by
    have : x ∈ IsLocalRing.maximalIdeal (WW p) := (IsLocalRing.mem_maximalIdeal x).2 hx
    rwa [(WittVector.irreducible p (k := kb p)).maximalIdeal_eq, Ideal.mem_span_singleton] at this
  obtain ⟨c, rfl⟩ := h1
  have := norm_wToC_pow_mul p 1 c
  rw [pow_one, pow_one, h] at this
  exact absurd this (not_le.2 (r_lt_one p))
end Formalism.L2.G.Pend
