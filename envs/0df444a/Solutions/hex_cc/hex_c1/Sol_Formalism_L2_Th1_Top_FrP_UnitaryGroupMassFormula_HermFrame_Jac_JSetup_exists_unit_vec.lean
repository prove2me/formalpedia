-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.exists_unit_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:56:35.971847+00:00
-- url     : https://prove2.me/submissions/a2a32514-e371-4ad7-8383-8107a961c290

import Definitions.hex_47.hex_36.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs
import Definitions.hex_d4.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_ExistsUnitVec
import Theorems.hex_30.hex_52.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_IntV_single
import Theorems.hex_da.hex_72.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_IntV_add
import Theorems.hex_3c.hex_fa.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_IntV_smul
import Theorems.hex_02.hex_bf.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_add_left
import Theorems.hex_ff.hex_67.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_add_right
import Theorems.hex_2e.hex_c2.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_smul_left
import Theorems.hex_b5.hex_33.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_smul_right
import Theorems.hex_ce.hex_a9.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_single
import Theorems.hex_8f.hex_61.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_exists_not_NU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
variable {K : Type*} [Field K] (S : JSetup K)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
theorem _root_.solution {Γ : Matrix ι ι K} (hΓ : S.IntM Γ) (hH : S.Herm Γ) (hU : S.UM Γ) (h0 : Γ ≠ 0) :
    ∃ (a : ι → K) (i : ι), S.IntV a ∧ ¬ S.NU (a i) ∧ S.hf Γ a a = 1 := by

  have key : ∀ (v : ι → K) (k : ι), S.IntV v → v k = 1 → S.hf Γ v v ∈ S.O →
      S.σ (S.hf Γ v v) = S.hf Γ v v → ¬ S.NU (S.hf Γ v v) →
      ∃ (a : ι → K) (i : ι), S.IntV a ∧ ¬ S.NU (a i) ∧ S.hf Γ a a = 1 := by
    intro v k hv hk hO hσ hn
    have hu0 : S.hf Γ v v ≠ 0 := by
      intro hz
      apply hn
      unfold NU
      exact ⟨0, S.O.zero_mem, by rw [hz, mul_zero]⟩
    have hinvO : (S.hf Γ v v)⁻¹ ∈ S.O := S.hinv _ hO hn
    have hinvσ : S.σ (S.hf Γ v v)⁻¹ = (S.hf Γ v v)⁻¹ := by
      rw [map_inv₀, hσ]
    have hinvn : ¬ ∃ y ∈ S.O, (S.hf Γ v v)⁻¹ = S.p * y := by
      rintro ⟨y, hy, hyeq⟩
      apply S.hone
      refine ⟨y * S.hf Γ v v, S.O.mul_mem hy hO, ?_⟩
      rw [← mul_assoc, ← hyeq, inv_mul_cancel₀ hu0]
    obtain ⟨w, hwO, hw⟩ := S.hnorm _ hinvO hinvσ hinvn
    refine ⟨w • v, k, S.IntV_smul hwO hv, ?_, ?_⟩
    · rw [Pi.smul_apply, hk, smul_eq_mul, mul_one]
      intro hwn
      unfold NU at hwn
      obtain ⟨y, hy, hyeq⟩ := hwn
      apply hinvn
      refine ⟨S.σ w * y, S.O.mul_mem (S.hσO w hwO) hy, ?_⟩
      rw [← hw, hyeq]
      ring
    · rw [S.hf_smul_left, S.hf_smul_right, ← mul_assoc, hw, inv_mul_cancel₀ hu0]
  have hσ2 : S.σ 2 = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one]
  have h2O : (2 : K) ∈ S.O := by
    have h11 := S.O.add_mem S.O.one_mem S.O.one_mem
    rwa [one_add_one_eq_two] at h11

  have diag : ∀ m : ι, ¬ S.NU (Γ m m) →
      ∃ (a : ι → K) (i : ι), S.IntV a ∧ ¬ S.NU (a i) ∧ S.hf Γ a a = 1 := by
    intro m hm
    have e : S.hf Γ (Pi.single m 1) (Pi.single m 1) = Γ m m := by
      rw [S.hf_single, map_one, one_mul, mul_one]
    refine key (Pi.single m 1) m (S.IntV_single m S.O.one_mem) (Pi.single_eq_same m 1) ?_ ?_ ?_
    · rw [e]; exact hΓ m m
    · rw [e]; exact hH m m
    · rw [e]; exact hm
  obtain ⟨i, j, hij⟩ := S.exists_not_NU hΓ hU h0
  by_cases hi : S.NU (Γ i i)
  swap
  · exact diag i hi
  by_cases hj : S.NU (Γ j j)
  swap
  · exact diag j hj

  have hne : i ≠ j := by
    rintro rfl
    exact hij hi
  have ht0 : Γ i j ≠ 0 := by
    intro hz
    apply hij
    unfold NU
    exact ⟨0, S.O.zero_mem, by rw [hz, mul_zero]⟩
  have hcO : (Γ i j)⁻¹ ∈ S.O := S.hinv _ (hΓ i j) hij
  have h1 : Γ i j * (Γ i j)⁻¹ = 1 := mul_inv_cancel₀ ht0
  have h2 : S.σ (Γ i j)⁻¹ * S.σ (Γ i j) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ht0, map_one]
  have hval : S.hf Γ (Pi.single i 1 + Pi.single j (Γ i j)⁻¹) (Pi.single i 1 + Pi.single j (Γ i j)⁻¹) =
      Γ i i + 2 + S.σ (Γ i j)⁻¹ * Γ j j * (Γ i j)⁻¹ := by
    rw [S.hf_add_left, S.hf_add_right, S.hf_add_right, S.hf_single, S.hf_single, S.hf_single,
      S.hf_single, map_one, ← hH i j]
    linear_combination h1 + h2
  refine key (Pi.single i 1 + Pi.single j (Γ i j)⁻¹) i
    (S.IntV_add (S.IntV_single i S.O.one_mem) (S.IntV_single j hcO)) ?_ ?_ ?_ ?_
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
  · rw [hval]
    exact S.O.add_mem (S.O.add_mem (hΓ i i) h2O) (S.O.mul_mem (S.O.mul_mem (S.hσO _ hcO) (hΓ j j)) hcO)
  · rw [hval]
    simp only [map_add, map_mul, hH i i, hH j j, S.hσσ (Γ i j)⁻¹ hcO, hσ2]
    ring
  · rw [hval]
    intro hn
    unfold NU at hn hi hj
    obtain ⟨y, hy, hyeq⟩ := hn
    obtain ⟨a, ha, hae⟩ := hi
    obtain ⟨b, hb, hbe⟩ := hj
    rw [hae, hbe] at hyeq
    have h2inv : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ S.h2
    apply S.hone
    refine ⟨(y - a - S.σ (Γ i j)⁻¹ * b * (Γ i j)⁻¹) * 2⁻¹,
      S.O.mul_mem (S.O.sub_mem (S.O.sub_mem hy ha)
        (S.O.mul_mem (S.O.mul_mem (S.hσO _ hcO) hb) hcO)) S.htwo, ?_⟩
    linear_combination (2 : K)⁻¹ * hyeq - h2inv
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
