-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_of_coeff_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:18.29819+00:00
-- url     : https://prove2.me/submissions/136e9965-45f8-4de6-b1d8-50ce0c459e88

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_cc.hex_69.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_11716f2d9d83
import Theorems.hex_e1.hex_91.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_teich_sub
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_2e.hex_92.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_add
import Theorems.hex_91.hex_84.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_of_mem_span
import Theorems.hex_d4.hex_92.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sum
import Theorems.hex_7d.hex_ac.Thm_GroundTheory_PAdicHodge_TeichLift_sub_partialSum_mem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {u v : Γ} {n : ℕ} {B η : ℝ} (hη : 0 ≤ η) (hηB : η ≤ B)
    (hu : ∀ i ≤ n, ‖T.coeff u i‖ ≤ B) (hv : ∀ i ≤ n, ‖T.coeff v i‖ ≤ B)
    (huv : ∀ i ≤ n, ‖T.coeff u i - T.coeff v i‖ ≤ η) :
    T.PrefixLe (u - v) n (B ^ (1 - ((p ^ n : ℕ) : ℝ)⁻¹) * η ^ ((p ^ n : ℕ) : ℝ)⁻¹) := by
  have hb0 : 0 ≤ B ^ (1 - ((p ^ n : ℕ) : ℝ)⁻¹) * η ^ ((p ^ n : ℕ) : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (hη.trans hηB) _) (Real.rpow_nonneg hη _)
  have hS : T.PrefixLe (∑ i ∈ Finset.range (n + 1), T.π ^ i * (T.teich (T.coeff u i) -
      T.teich (T.coeff v i))) n (B ^ (1 - ((p ^ n : ℕ) : ℝ)⁻¹) * η ^ ((p ^ n : ℕ) : ℝ)⁻¹) := by
    refine T.prefixLe_sum _ _ hb0 fun i hi => ?_
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    exact T.prefixLe_π_pow_mul (T.prefixLe_teich_sub (hu i hi') (hv i hi') (huv i hi') hη hηB n) i
  have hR : u - v - ∑ i ∈ Finset.range (n + 1), T.π ^ i * (T.teich (T.coeff u i) -
      T.teich (T.coeff v i)) ∈ Ideal.span {T.π ^ (n + 1)} := by
    have e : ∑ i ∈ Finset.range (n + 1), T.π ^ i * (T.teich (T.coeff u i) - T.teich (T.coeff v i)) =
        T.partialSum u (n + 1) - T.partialSum v (n + 1) := by
      simp only [partialSum, finSum, ← Finset.sum_sub_distrib, mul_sub]
    rw [e, show u - v - (T.partialSum u (n + 1) - T.partialSum v (n + 1)) =
      (u - T.partialSum u (n + 1)) - (v - T.partialSum v (n + 1)) by ring]
    exact sub_mem (T.sub_partialSum_mem u _) (T.sub_partialSum_mem v _)
  have := T.prefixLe_add hS (T.prefixLe_of_mem_span hR hb0)
  rwa [add_sub_cancel] at this
end GroundTheory.PAdicHodge.TeichLift
