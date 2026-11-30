-- Prove2me | solution 1 for Formalism.L2.G.Pend.wToC_mem_Wp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:42:12.517343+00:00
-- url     : https://prove2.me/submissions/13a10b46-6ad1-4aa0-b771-e7c9f82d9bf9

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_7c.hex_59.Thm_Formalism_L2_G_Pend_norm_wToC_pow_mul
import Theorems.hex_eb.hex_52.Thm_Formalism_L2_G_Pend_wToC_teich_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (x : WW p) : wToC p x ∈ Formalism.MainNotions.GL3Theta.Wp p := by
  show wToC p x ∈ closure ((Subring.closure (muP p) : Subring ℂ_[p]) : Set ℂ_[p])
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (r_lt_one p)
  obtain ⟨c, hc⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x N
  refine ⟨wToC p (∑ i ∈ Finset.Iic N, (WittVector.teichmuller p
        (((_root_.frobeniusEquiv (kb p) p).symm ^ i) (x.coeff i)) * (p : WW p) ^ i)), ?_, ?_⟩
  · rw [map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact Subring.mul_mem _ (wToC_teich_mem p _) (Subring.pow_mem _ (natCast_mem _ p) i)
  · rw [dist_eq_norm, ← map_sub, hc]
    refine lt_of_le_of_lt (norm_wToC_pow_mul p (N + 1) c) (lt_of_le_of_lt ?_ hN)
    exact pow_le_pow_of_le_one (r_nonneg p) (r_lt_one p).le (Nat.le_succ N)
end Formalism.L2.G.Pend
