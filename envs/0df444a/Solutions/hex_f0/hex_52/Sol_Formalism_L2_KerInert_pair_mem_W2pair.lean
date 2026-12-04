-- Prove2me | solution 1 for Formalism.L2.KerInert.pair_mem_W2pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:10.820294+00:00
-- url     : https://prove2.me/submissions/b85a495c-19ee-4ca0-874f-ea64d873cf1f

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_9a.hex_d2.Thm_Formalism_L2_KerInert_teich_mem
import Theorems.hex_55.hex_7a.Thm_Formalism_L2_KerInert_coeff_fix
import Theorems.hex_7c.hex_59.Thm_Formalism_L2_G_Pend_norm_wToC_pow_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert
theorem _root_.solution {α : WW p} (hα : (Formalism.MainNotions.FormalGroupSystem.sigW p)^[2] α = α) :
    (wToC p α, wToC p (Formalism.MainNotions.FormalGroupSystem.sigW p α)) ∈ W2pair p := by
  show pairHom p α ∈ closure (Subring.closure (gensP p) : Set (ℂ_[p] × ℂ_[p]))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (r_lt_one p)
  obtain ⟨c, hc⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff α n
  set S := ∑ i ∈ Finset.Iic n, WittVector.teichmuller p
    (((_root_.frobeniusEquiv (kb p) p).symm ^ i) (α.coeff i)) * (p : WW p) ^ i with hS
  refine ⟨pairHom p S, ?_, ?_⟩
  · rw [hS, map_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [map_mul, map_pow, map_natCast]
    refine Subring.mul_mem _ (teich_mem ?_) (Subring.pow_mem _ (natCast_mem _ p) i)
    rw [← map_pow, coeff_fix hα]
  · rw [dist_eq_norm, ← map_sub, hc, Prod.norm_def]
    have h1 : ‖wToC p ((p : WW p) ^ (n + 1) * c)‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := norm_wToC_pow_mul p (n + 1) c
    have h2 : ‖wToC p (Formalism.MainNotions.FormalGroupSystem.sigW p ((p : WW p) ^ (n + 1) * c))‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
      rw [map_mul, map_pow, map_natCast]
      exact norm_wToC_pow_mul p (n + 1) _
    have h3 : ((p : ℝ)⁻¹) ^ (n + 1) ≤ ((p : ℝ)⁻¹) ^ n :=
      pow_le_pow_of_le_one (r_nonneg p) (r_lt_one p).le (Nat.le_succ n)
    exact lt_of_le_of_lt (max_le (h1.trans h3) (h2.trans h3)) hn
end Formalism.L2.KerInert
