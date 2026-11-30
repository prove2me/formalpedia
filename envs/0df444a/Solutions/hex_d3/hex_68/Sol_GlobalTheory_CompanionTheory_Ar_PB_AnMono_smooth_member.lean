-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.AnMono.smooth_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:37.829083+00:00
-- url     : https://prove2.me/submissions/09ae38af-01f6-4947-ad7b-a450d24f54f4

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Theorems.hex_a5.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_exp_one_le_rW
import Theorems.hex_f4.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_one_le_log_rW
import Theorems.hex_4f.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_continuous_of_smooth
import Theorems.hex_67.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isRegFamilyC2_const
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isPsh_add_rsmul
import Theorems.hex_a4.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Giv_epsT_eq_mul
import Theorems.hex_90.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_log_inv_bounds
import Theorems.hex_48.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_loglog_quot_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.AnMono
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.PB.AnMono
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X) (s : X → X → ℂ)
    (hΘ : IsPotential A Θ) (hΘp : IsPsh A Θ) (hs : ∀ y, logNormSec L s y ≤ 0) (th : LocPot X)
    (u : X → ℝ) (hth : IsPotential A th) (hu : A.Smooth u) (hp : IsPsh A (th + LocPot.ofFun u)) :
    ∃ C₀, IsSingWeight A L s th u C₀ ∧
      IsRegFamily A Θ L s th u (fun _ => u) C₀ (Real.exp (-Real.exp 1)) ∧
        IsRegFamilyC2 A s u (fun _ => u) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_smooth A u hu).continuousOn
  have hb : ∀ y, |u y| ≤ |M| + 1 := fun y => by
    have := hM y (Set.mem_univ y)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  set C₀ : ℝ := |M| + 1 with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  refine ⟨C₀, ⟨hth, fun j => (hu j).mono ?_, fun x j y hy w => ?_, fun y _ => ?_⟩, ?_,
    isRegFamilyC2_const A s u⟩
  · exact fun z hz => ⟨hz.1, Set.mem_univ _⟩
  · exact hp x j y ⟨hy.1, hy.2.1⟩ w
  · have hl := one_le_log_rW L s hs y
    have h := abs_le.1 (hb y)
    constructor
    · nlinarith
    · exact h.2
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    refine ⟨Real.exp_pos _, ?_, fun t ht htt => ?_⟩
    · exact Real.exp_lt_one_iff.2 (by linarith)
    have hl := GlobalTheory.CompanionTheory.Ar.Giv.log_inv_bounds ht htt
    have hq := GlobalTheory.CompanionTheory.Ar.Giv.loglog_quot_nonneg ht htt
    have hε : 0 ≤ epsT C₀ t := by
      rw [GlobalTheory.CompanionTheory.Ar.Giv.epsT_eq_mul]
      exact mul_nonneg hC0 hq
    have hε' : ∀ t', 0 < t' → t' ≤ Real.exp (-Real.exp 1) → 0 ≤ C₀ * epsT C₀ t' := fun t' h0 h1 => by
      rw [GlobalTheory.CompanionTheory.Ar.Giv.epsT_eq_mul]
      exact mul_nonneg hC0 (mul_nonneg hC0 (GlobalTheory.CompanionTheory.Ar.Giv.loglog_quot_nonneg h0 h1))
    have h3 : 0 ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht.le _
    refine ⟨hu, fun y => (abs_le.1 (hb y)).2, fun y _ => le_rfl, fun y => ?_,
      isPsh_add_rsmul A Θ th u hΘ hΘp hth hu hε hp, fun y _ _ => by linarith, fun y _ => ?_,
      fun t' htt' ht' y => ?_⟩
    · have h := abs_le.1 (hb y)
      nlinarith [hl.2]
    · have := mul_nonneg hε (he.le.trans (exp_one_le_rW L s hs y))
      linarith
    · have := hε' t' (ht.trans_le htt') ht'
      linarith
end GlobalTheory.CompanionTheory.Ar.PB.AnMono
