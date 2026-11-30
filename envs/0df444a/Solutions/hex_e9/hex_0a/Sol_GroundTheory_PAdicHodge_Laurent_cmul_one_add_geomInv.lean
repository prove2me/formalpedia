-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.cmul_one_add_geomInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:09:17.346644+00:00
-- url     : https://prove2.me/submissions/a0630809-6fd7-4d1c-bcde-89c09a2f64ee

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_19.hex_7c.Thm_GroundTheory_PAdicHodge_Laurent_tendsto_geom_term
import Theorems.hex_89.hex_e5.Thm_GroundTheory_PAdicHodge_Laurent_add_cmul
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_24.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_single_zero_one_cmul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b u : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hρ : 0 < ρ) (hu : ConvergesAt u ρ) (hq : gaussNorm u ρ < 1) :
    cmul (Pi.single 0 1 + u) (geomInv u) = Pi.single 0 1 := by
  have hw := hu.geomInv hρ hq
  rw [add_cmul hρ (convergesAt_single 0 1 ρ) hu hw, single_zero_one_cmul]
  funext n
  have hsum : Summable (Function.uncurry fun i (k : ℕ) => u i * ((-1) ^ k * cpow u k (n - i))) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq' : Tendsto (fun k : ℕ => gaussNorm u ρ ^ k) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (gaussNorm_nonneg hρ) hq
    have h := (tendsto_mul_cofinite_nhds_zero hu hq').div_const (ρ ^ n)
    rw [zero_div] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ⟨i, k⟩ => ?_) h
    simp only [Function.uncurry_apply_pair, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    have hρn : 0 < ρ ^ n := zpow_pos hρ n
    rw [le_div_iff₀ hρn]
    have e : ρ ^ n = ρ ^ i * ρ ^ (n - i) := by rw [← zpow_add₀ hρ.ne']; congr 1; ring
    rw [e]
    have h1 := weight_cpow_le hρ hu k (n - i)
    calc ‖u i‖ * ‖cpow u k (n - i)‖ * (ρ ^ i * ρ ^ (n - i))
        = (‖u i‖ * ρ ^ i) * (‖cpow u k (n - i)‖ * ρ ^ (n - i)) := by ring
      _ ≤ (‖u i‖ * ρ ^ i) * gaussNorm u ρ ^ k :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have e1 : cmul u (geomInv u) n = ∑' k : ℕ, (-1) ^ k * cpow u (k + 1) n := by
    simp only [cmul, geomInv, cpow]
    simp_rw [← tsum_mul_left]
    rw [← hsum.tsum_comm]
    congr 1; funext k
    congr 1; funext i; ring
  have e2 : geomInv u n = (Pi.single 0 (1 : K) : ℤ → K) n - ∑' k : ℕ, (-1) ^ k * cpow u (k + 1) n := by
    unfold geomInv
    rw [NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_geom_term hρ hu hq n) |>.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, cpow, pow_succ, mul_neg, mul_one, neg_mul, tsum_neg]
    ring
  rw [Pi.add_apply, e1, e2, Pi.single_apply]
  ring
end GroundTheory.PAdicHodge.Laurent
