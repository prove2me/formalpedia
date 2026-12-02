-- Prove2me | solution 1 for UnitaryProducts.cfc_argBranch_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:10:56.690921+00:00
-- url     : https://prove2.me/submissions/cd40c646-2e08-49d3-9ab9-a097f1e99fc6

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Theorems.hex_aa.hex_5b.Thm_UnitaryProducts_continuousOn_argBranch
public import Theorems.hex_65.hex_66.Thm_UnitaryProducts_exp_mul_I_mem_argDomain
public import Theorems.hex_46.hex_73.Thm_UnitaryProducts_argBranch_exp_mul_I
public import Theorems.hex_6c.hex_63.Thm_UnitaryProducts_evol_one_eq_cfc_exp

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] {A : 𝕄} {α r : ℝ} (hr : r < π)
    (hA : A.IsHermitian) (hAn : ‖A - ((-α : ℝ) : ℂ) • 1‖ ≤ r) :
    cfc (argBranch α) (evol A 1) = A := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hnormal : IsStarNormal A := hsa.isStarNormal
  have hspecA : ∀ z ∈ spectrum ℂ A, ∃ lam : ℝ, |lam + α| ≤ r ∧ z = (lam : ℂ) := by
    intro z hz
    obtain ⟨lam, rfl⟩ : ∃ lam : ℝ, z = (lam : ℂ) :=
      ⟨z.re, IsSelfAdjoint.mem_spectrum_eq_re hsa hz⟩
    refine ⟨lam, ?_, rfl⟩
    have hmem : (lam : ℂ) - ((-α : ℝ) : ℂ) ∈ spectrum ℂ (A - algebraMap ℂ 𝕄 ((-α : ℝ) : ℂ)) := by
      rw [← spectrum.sub_singleton_eq]
      exact Set.sub_mem_sub hz rfl
    have hnorm := spectrum.norm_le_norm_of_mem hmem
    rw [← Algebra.algebraMap_eq_smul_one] at hAn
    have h1 : ‖(lam : ℂ) - ((-α : ℝ) : ℂ)‖ = |lam + α| := by
      rw [show ((lam : ℂ) - ((-α : ℝ) : ℂ)) = ((lam + α : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [h1] at hnorm
    exact hnorm.trans hAn
  have hcontg : ContinuousOn (fun z : ℂ ↦ Complex.exp (-I * z)) (spectrum ℂ A) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hconv (lam : ℝ) : Complex.exp (-I * (lam : ℂ)) = Complex.exp (((-lam : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  have himg : ∀ z ∈ (fun z : ℂ ↦ Complex.exp (-I * z)) '' spectrum ℂ A, z ∈ argDomain α := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨lam, hlam, rfl⟩ := hspecA y hy
    change Complex.exp (-I * (lam : ℂ)) ∈ argDomain α
    rw [hconv]
    refine exp_mul_I_mem_argDomain ?_
    have : |(-lam) - α| = |lam + α| := by
      rw [show (-lam) - α = -(lam + α) by ring, abs_neg]
    rw [this]
    exact lt_of_le_of_lt hlam hr
  have hcontf : ContinuousOn (argBranch α)
      ((fun z : ℂ ↦ Complex.exp (-I * z)) '' spectrum ℂ A) :=
    (continuousOn_argBranch α).mono himg
  rw [evol_one_eq_cfc_exp A hA,
    ← cfc_comp (R := ℂ) (argBranch α) (fun z ↦ Complex.exp (-I * z)) A hnormal hcontf hcontg]
  have hcongr : cfc (argBranch α ∘ fun z : ℂ ↦ Complex.exp (-I * z)) A = cfc (id : ℂ → ℂ) A := by
    refine cfc_congr fun z hz ↦ ?_
    obtain ⟨lam, hlam, rfl⟩ := hspecA z hz
    have habs : |(-lam) - α| < π := by
      rw [show (-lam) - α = -(lam + α) by ring, abs_neg]
      exact lt_of_le_of_lt hlam hr
    change argBranch α (Complex.exp (-I * (lam : ℂ))) = id (lam : ℂ)
    rw [hconv, argBranch_exp_mul_I habs]
    simp
  rw [hcongr, cfc_id ℂ A]
end UnitaryProducts
