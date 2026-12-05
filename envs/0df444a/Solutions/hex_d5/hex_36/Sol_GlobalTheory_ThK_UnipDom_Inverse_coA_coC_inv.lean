-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.Inverse.coA_coC_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:21.508611+00:00
-- url     : https://prove2.me/submissions/ced1c20b-a555-4e09-b51b-9ee9fc23a31c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_add_left
import Theorems.hex_ab.hex_70.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_incV
import Theorems.hex_0d.hex_25.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_mulVec
import Theorems.hex_bd.hex_ee.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_smul_left
import Theorems.hex_e0.hex_82.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_sub_left
import Theorems.hex_97.hex_d0.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_swap
import Theorems.hex_52.hex_7b.Thm_GlobalTheory_ThK_UnipDom_Inverse_mem_unipSet
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_ThK_UnipDom_Inverse_sigma_sigma
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem portHelper87a7c6489860 {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a b : UA σ J) : mat (a * b) = mat a * mat b := rfl
end GlobalTheory.ThK.UnipDom.Inverse
end
end


section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem portHelperfee158182b93 {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} : mat (1 : UA σ J) = 1 := rfl
end GlobalTheory.ThK.UnipDom.Inverse
end
end


section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem portHelper685034f36340 {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) (v : Fin n → AE F E) :
    mat g⁻¹ *ᵥ (mat g *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← GlobalTheory.ThK.UnipDom.Inverse.portHelper87a7c6489860, inv_mul_cancel, GlobalTheory.ThK.UnipDom.Inverse.portHelperfee158182b93, Matrix.one_mulVec]
end GlobalTheory.ThK.UnipDom.Inverse
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ),
    IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ u ∈ unip σ W H', coA σ W.J H' u⁻¹ = -coA σ W.J H' u ∧ coC σ W.J H' u⁻¹ = -cA σ (coC σ W.J H' u) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ hCM hW hH u hu
  have hσ := sigma_sigma hCM
  obtain ⟨hx, hz⟩ := mem_unipSet hu
  have hxinv : mat u⁻¹ *ᵥ incV F H'.x = incV F H'.x := (mem_unipSet (Subgroup.inv_mem _ hu)).1
  have hxy : fA σ W.J (incV F H'.x) (incV F H'.y) = 1 := by rw [fA_incV, hH.xy, map_one]
  refine ⟨funext fun j => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hz (Pi.single j 1)
    have h0 : fA σ W.J (incM F H'.ι *ᵥ Pi.single j 1) (incV F H'.y) = 0 := by
      have : incM F H'.ι *ᵥ (Pi.single j 1 : Fin d₁ → AE F E) = incV F (H'.ι *ᵥ Pi.single j 1) := by
        funext i; simp [incM, incV, Matrix.mulVec_single_one, Matrix.transpose_apply]
      rw [this, fA_incV, (hH.orth _).2, map_zero]
    have hinv : mat u⁻¹ *ᵥ (incM F H'.ι *ᵥ Pi.single j 1) = incM F H'.ι *ᵥ Pi.single j 1 - a • incV F H'.x := by
      have h := congrArg (mat u⁻¹ *ᵥ ·) ha
      simp only [GlobalTheory.ThK.UnipDom.Inverse.portHelper685034f36340, Matrix.mulVec_add, Matrix.mulVec_smul, hxinv] at h
      rw [eq_sub_iff_add_eq, ← h]
    simp only [coA, Pi.neg_apply]
    rw [hinv, ha, fA_sub_left, fA_add_left, fA_smul_left, h0, hxy]
    ring
  · have h := fA_mulVec σ W.J u (mat u⁻¹ *ᵥ incV F H'.y) (incV F H'.y)
    rw [Matrix.mulVec_mulVec, ← GlobalTheory.ThK.UnipDom.Inverse.portHelper87a7c6489860, mul_inv_cancel, GlobalTheory.ThK.UnipDom.Inverse.portHelperfee158182b93, Matrix.one_mulVec] at h
    simp only [coC]
    rw [← h, fA_swap hσ hW.skew]
