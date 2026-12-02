-- Prove2me | solution 2 for Formalism.L2.G.Pend.Wp_le_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:58:12.748531+00:00
-- url     : https://prove2.me/submissions/20222f29-6f17-4d50-8bd5-b306c8b6efa8

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_6f.hex_69.Thm_Formalism_L2_G_Pend_mem_range_of_closure
import Theorems.hex_78.hex_85.Thm_Formalism_L2_G_Pend_root_mem_range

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
theorem _root_.solution : Formalism.MainNotions.GL3Theta.Wp p ≤ (wToC p).range := by
  apply Subring.topologicalClosure_minimal
  · rw [Subring.closure_le]
    rintro ζ ⟨n, hn, hc, hζ⟩
    exact root_mem_range p hn hc hζ
  · rw [RingHom.coe_range]
    exact isClosed_of_closure_subset fun y hy => mem_range_of_closure p hy
end Formalism.L2.G.Pend
