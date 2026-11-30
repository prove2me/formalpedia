-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.InfProd.dvd_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:30.441761+00:00
-- url     : https://prove2.me/submissions/b3d4b170-b9de-46d2-826b-d33e31ff4aac

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_8f.hex_3a.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_one_le_norm_part
import Theorems.hex_3c.hex_b3.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_part_ne_zero
import Theorems.hex_4c.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_tendsto_part

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
open GroundTheory.PAdicHodge.TeichLift.InfProd
variable {T} (F : T.InfProd ρ0)
namespace GroundTheory.PAdicHodge.TeichLift.InfProd
theorem _root_.solution {x : T.RobbaExt ρ0} (h : ∀ n, F.part n ∣ x) : F.prod ∣ x := by
  choose y hy using h
  have hstep : ∀ n, y n = F.g n * y (n + 1) := fun n => by
    have e : F.part n * y n = F.part n * (F.g n * y (n + 1)) := by
      rw [← hy n, hy (n + 1), part_succ, mul_assoc]
    exact mul_left_cancel₀ (F.part_ne_zero n) e
  have hyb : ∀ n (ρ : Set.Ioc (0 : ℝ) ρ0), T.extNorm ρ0 ρ (y n) ≤ T.extNorm ρ0 ρ x := fun n ρ => by
    have e := congrArg (T.extNorm ρ0 ρ) (hy n)
    rw [extNorm_mul] at e
    rw [e]
    exact le_mul_of_one_le_left (T.extNorm_nonneg _ _) (F.one_le_norm_part n ρ)
  have hc : CauchySeq y := by
    refine T.cauchySeq_of_increments fun ρ => ?_
    have hmul := (F.tendsto_sub_one ρ).const_mul (T.extNorm ρ0 ρ x)
    rw [mul_zero] at hmul
    refine squeeze_zero (fun n => T.extNorm_nonneg _ _) (fun n => ?_) hmul
    rw [hstep n, show y (n + 1) - F.g n * y (n + 1) = -((F.g n - 1) * y (n + 1)) by ring,
      extNorm_neg, extNorm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hyb _ ρ) (T.extNorm_nonneg _ _)
  obtain ⟨yl, hyl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨yl, ?_⟩
  have hlim : Tendsto (fun n => F.part n * y n) atTop (𝓝 (F.prod * yl)) :=
    F.tendsto_part.mul hyl
  have hconst : (fun n => F.part n * y n) = fun _ => x := funext fun n => (hy n).symm
  rw [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim
end GroundTheory.PAdicHodge.TeichLift.InfProd
