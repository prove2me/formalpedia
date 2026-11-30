-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigen_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:49.866453+00:00
-- url     : https://prove2.me/submissions/afcf8432-726c-40cc-bec2-f81b2ce7f206

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_5b.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_SeqCauchy_twistFrob
import Theorems.hex_0e.hex_34.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_fixed
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_ab.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_piE_mul_piInvE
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (hn : 0 < n) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ v : Fin n → T.RobbaExt ρ, v ≠ 0 ∧
      ∀ i, ∑ j, T.res (F.powRadius_le_self ρ) (A i j) * F.extFrob ρ (v j) =
        T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) (v i) := by
  have hq2 : 2 ≤ p ^ F.a := F.two_le_q ha
  set f : Fin n → Fin n → ℝ := fun i j => T.extNorm ρ (F.radPow ρ) (A i j) +
    T.extNorm ρ (F.radPow ρ) (A' i j) + T.extNorm ρ (F.radPow2 ρ) (A' i j) with hf
  have hfe : ∀ i j, f i j = T.extNorm ρ (F.radPow ρ) (A i j) +
      T.extNorm ρ (F.radPow ρ) (A' i j) + T.extNorm ρ (F.radPow2 ρ) (A' i j) := fun i j => rfl
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => by
    have := T.extNorm_nonneg (F.radPow ρ) (A i j)
    have := T.extNorm_nonneg (F.radPow ρ) (A' i j)
    have := T.extNorm_nonneg (F.radPow2 ρ) (A' i j)
    rw [hfe]; linarith
  set C : ℝ := 1 + ∑ i, ∑ j, f i j with hCdef
  have hfC : ∀ i j, f i j ≤ C := fun i j => by
    have h1 := Finset.single_le_sum (f := fun j => f i j) (fun j _ => hf0 i j) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf0 i j) (Finset.mem_univ i)
    rw [hCdef]; linarith
  have hC1 : 1 ≤ C := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hf0 i j
    rw [hCdef]; linarith
  have hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C := fun i j => by
    have := hfC i j
    have := T.extNorm_nonneg (F.radPow ρ) (A' i j)
    have := T.extNorm_nonneg (F.radPow2 ρ) (A' i j)
    rw [hfe] at *; linarith
  have hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C := fun i j => by
    have := hfC i j
    have := T.extNorm_nonneg (F.radPow ρ) (A i j)
    have := T.extNorm_nonneg (F.radPow2 ρ) (A' i j)
    rw [hfe] at *; linarith
  have hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C := fun i j => by
    have := hfC i j
    have := T.extNorm_nonneg (F.radPow ρ) (A i j)
    have := T.extNorm_nonneg (F.radPow ρ) (A' i j)
    rw [hfe] at *; linarith

  have hσ0 : (0 : ℝ) < F.powRadius ρ := (F.powRadius ρ).2.1
  have hσ1 : (F.powRadius ρ : ℝ) < 1 := (F.powRadius ρ).2.2
  have hl1 : (F.powRadius ρ : ℝ) ^ (p ^ F.a - 1) < 1 := pow_lt_one₀ hσ0.le hσ1 (by omega)
  have hK : 0 < 8 * 2 ^ p ^ F.a * C ^ 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hK) hl1
  refine ⟨N₀, fun N hN => ?_⟩
  have hN' : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1 := by
    have h1 : (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ ((F.powRadius ρ : ℝ) ^ (p ^ F.a - 1)) ^ N₀ := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_of_le_one (pow_nonneg hσ0.le _) hl1.le hN
    calc 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤
        8 * 2 ^ p ^ F.a * C ^ 2 * (8 * 2 ^ p ^ F.a * C ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (h1.trans hN₀.le) hK.le
      _ = 1 := mul_inv_cancel₀ hK.ne'
  obtain ⟨v, hv0, hv⟩ := exists_fixed ha A A' hAA N hC1 hAσ hA'σ hA'σ2 hN' ⟨0, hn⟩
  refine ⟨v, hv0, fun i => ?_⟩
  have h := congrFun hv i
  simp only [twistDiff, twistFrob, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h
  rw [← h, ← mul_assoc, ← mul_pow, piE_mul_piInvE, one_pow, one_mul]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
