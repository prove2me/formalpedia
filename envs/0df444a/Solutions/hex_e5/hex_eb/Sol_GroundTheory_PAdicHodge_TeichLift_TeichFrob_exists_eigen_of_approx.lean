-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigen_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:05.335577+00:00
-- url     : https://prove2.me/submissions/5c6a923e-f4a4-4b8d-bcdd-93f94917f8ef

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Theorems.hex_13.hex_a2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_fixed_of_approx
import Theorems.hex_91.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistDiff_one_apply
import Theorems.hex_b0.hex_2b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_sub_eq_piE_pow_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_01.hex_b4.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_piInvE
import Theorems.hex_ab.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_piE_mul_piInvE
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_52.hex_ec.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1} (N : ℕ)
    (u : ℕ → T.RobbaExt ρ)
    (hu1 : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, T.extNorm ρ (topRad ρ) (u J - u K) ≤ ε)
    (hu2 : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, T.extNorm ρ (F.radPow ρ) (u J - u K) ≤ ε)
    (hsmall : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, T.extNorm (F.powRadius ρ) (topRad _)
      (F.extFrob ρ (u J) - T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) (u J)) ≤ ε) :
    ∃ g : T.RobbaExt ρ, (∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
        T.extNorm ρ (topRad ρ) (g - u J) ≤ ε ∧ T.extNorm ρ (F.radPow ρ) (g - u J) ≤ ε) ∧
      F.extFrob ρ g = T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) g := by
  set U : ℕ → Fin 1 → T.RobbaExt ρ := fun J _ => u J with hUdef
  set σ := F.powRadius ρ with hσ
  have hσ0 : (0 : ℝ) < σ := σ.2.1

  have hinv : T.extNorm σ (topRad σ) (T.piInvE σ ^ N) = ((σ : ℝ) ^ N)⁻¹ := by
    rw [extNorm_pow', extNorm_piInvE]
    simp [topRad, inv_pow]
  have hsm : SeqSmall (fun J => twistDiff (F := F) (1 : Matrix (Fin 1) (Fin 1) (T.RobbaExt ρ)) N (U J))
      (topRad σ) := by
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := hsmall ((σ : ℝ) ^ N * ε) (mul_pos (pow_pos hσ0 N) hε)
    refine ⟨J₀, fun J hJ i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    show T.extNorm σ (topRad σ)
      (twistDiff (F := F) (1 : Matrix (Fin 1) (Fin 1) (T.RobbaExt ρ)) N (U J) 0) ≤ ε
    rw [twistDiff_one_apply]
    have e : T.piInvE σ ^ N * F.extFrob ρ (u J) - T.res (F.powRadius_le_self ρ) (u J) =
        T.piInvE σ ^ N * (F.extFrob ρ (u J) - T.piE σ ^ N * T.res (F.powRadius_le_self ρ) (u J)) := by
      have h := T.piE_mul_piInvE σ
      have h' : T.piInvE σ ^ N * T.piE σ ^ N = 1 := by rw [← mul_pow, mul_comm, h, one_pow]
      linear_combination (T.res (F.powRadius_le_self ρ) (u J)) * h'
    show T.extNorm σ (topRad σ) (T.piInvE σ ^ N * F.extFrob ρ (u J) -
      T.res (F.powRadius_le_self ρ) (u J)) ≤ ε
    rw [e, extNorm_mul, hinv]
    have h1 := hJ₀ J hJ
    calc ((σ : ℝ) ^ N)⁻¹ * T.extNorm σ (topRad σ)
          (F.extFrob ρ (u J) - T.piE σ ^ N * T.res (F.powRadius_le_self ρ) (u J))
        ≤ ((σ : ℝ) ^ N)⁻¹ * ((σ : ℝ) ^ N * ε) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (pow_nonneg hσ0.le N))
      _ = ε := by field_simp
  obtain ⟨g, hg, hfix⟩ := exists_fixed_of_approx ha (1 : Matrix (Fin 1) (Fin 1) (T.RobbaExt ρ)) N U
    (fun ε hε => (hu1 ε hε).imp fun J₀ h J hJ K hK _ => h J hJ K hK)
    (fun ε hε => (hu2 ε hε).imp fun J₀ h J hJ K hK _ => h J hJ K hK) hsm
  refine ⟨g 0, fun ε hε => (hg ε hε).imp fun J₀ h J hJ => h J hJ 0, ?_⟩
  have h0 := congrFun hfix 0
  rw [twistDiff_one_apply, Pi.zero_apply] at h0
  have e := extFrob_sub_eq_piE_pow_mul (F := F) N (g 0)
  rw [h0, mul_zero] at e
  exact sub_eq_zero.1 e
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
