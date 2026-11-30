-- Prove2me | solution 1 for Formalism.L2.G.Pend.wToC_teich_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:30:37.314407+00:00
-- url     : https://prove2.me/submissions/76b27771-4008-490d-b146-fe0d15d951f6

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_67.hex_0b.Thm_Formalism_L2_G_Pend_exists_coprime_pow_eq_one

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
namespace Formalism.L2.G.Pend
theorem _root_.solution (y : kb p) : wToC p (WittVector.teichmuller p y) ∈ Subring.closure (muP p) := by
  by_cases hy : y = 0
  · rw [hy, WittVector.teichmuller_zero, map_zero]
    exact Subring.zero_mem _
  · obtain ⟨m, hm, hc, h1⟩ := exists_coprime_pow_eq_one p hy
    exact Subring.subset_closure ⟨m, hm, hc, by rw [← map_pow, ← map_pow, h1, map_one, map_one]⟩
end Formalism.L2.G.Pend
