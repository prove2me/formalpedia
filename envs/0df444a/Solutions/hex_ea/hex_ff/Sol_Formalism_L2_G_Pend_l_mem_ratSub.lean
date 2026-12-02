-- Prove2me | solution 1 for Formalism.L2.G.Pend.l_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:19:12.118016+00:00
-- url     : https://prove2.me/submissions/b553f0c3-945b-44c5-a2a5-9a1c5f9bc846

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_61.hex_f5.Thm_Formalism_L2_G_Pend_mem_ratSub
import Theorems.hex_44.hex_11.Thm_Formalism_L2_G_Pend_wq_mem_ratSub
import Theorems.hex_6d.hex_b5.Thm_Formalism_L2_G_Pend_omega_mem_ratSub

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
theorem _root_.solution (g : G1 p) (hW : IsWq g.W g.wq) (hM : ModelOverW g.lam g.abelian₂ g.C) : g.l ∈ ratSub p := by
  have hω : omegaW g.W g.wq ∈ ratSub p :=
    omega_mem_ratSub (wq_mem_ratSub hW hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2) hM.1 hM.2.2.1
  rw [mem_ratSub] at hω ⊢
  intro n
  unfold G1.l flog
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · exact ⟨0, map_zero _⟩
  · obtain ⟨z, hz⟩ := hω (n - 1)
    exact ⟨z / (n : K0 p), by rw [map_div₀, map_natCast, hz]⟩
end Formalism.L2.G.Pend
