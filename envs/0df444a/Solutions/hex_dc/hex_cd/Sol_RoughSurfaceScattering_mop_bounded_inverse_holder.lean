-- Prove2me | solution 1 for RoughSurfaceScattering.mop_bounded_inverse_holder
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:43:58.252736+00:00
-- url     : https://prove2.me/submissions/bef15ce5-bffc-48ad-8ae0-79b51e14b31d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_9b.hex_98.Thm_RoughSurfaceScattering_mop_injective
import Theorems.hex_8e.hex_cd.Thm_RoughSurfaceScattering_mop_injective_surjective
import Theorems.hex_71.hex_2c.Thm_RoughSurfaceScattering_mop_sup_stability
import Theorems.hex_1b.hex_68.Thm_RoughSurfaceScattering_mop_holder_regularity

open MeasureTheory
open RoughSurfaceScattering

lemma mbi_sup_nonneg {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) : 0 ≤ supNormGam g :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma mbi_sup_le_h0 {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (α : ℝ) (g : ℝ → E) :
    supNormGam g ≤ holderNorm0 f α g :=
  le_add_of_nonneg_right
    (Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

lemma mbi_sup_le_h1 (f : ℝ → ℝ) (α : ℝ) (g : ℝ → ℂ) : supNormGam g ≤ holderNorm1 f α g :=
  le_add_of_nonneg_right (le_trans (mbi_sup_nonneg _) (mbi_sup_le_h0 f α _))

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) :
    ∃ C : ℝ, ∀ g1 g2 : ℝ → ℂ, IsBC1AlphaGam f α g1 → IsBC0AlphaGam f α g2 →
      ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
        Mop f kp km μ hm hp φ ψ = (g1, g2) ∧
        holderNorm1 f α φ + holderNorm0 f α ψ ≤ C * (holderNorm1 f α g1 + holderNorm0 f α g2) := by
  have hinj := fun φ ψ hφ hψ h0 =>
    mop_injective f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ h0
  obtain ⟨CA, hCA⟩ := mop_sup_stability f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp hinj
  obtain ⟨CB, hCB⟩ := mop_holder_regularity f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
  set CA' := max CA 0
  set CB' := max CB 0
  refine ⟨CB' * (CA' + 1), fun g1 g2 hg1 hg2 => ?_⟩
  obtain ⟨φ, ψ, hφ, hψ, hM⟩ :=
    mop_injective_surjective f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp hinj g1 g2 hg1 hg2
  refine ⟨φ, ψ, hφ, hψ, hM, ?_⟩
  have hA := hCA φ ψ hφ hψ
  have hB := hCB φ ψ hφ hψ
  rw [hM] at hA hB
  simp only at hA hB
  set H := holderNorm1 f α g1 + holderNorm0 f α g2
  have hs1 := mbi_sup_le_h1 f α g1
  have hs2 := mbi_sup_le_h0 f α g2
  have hsg0 : 0 ≤ supNormGam g1 + supNormGam g2 := add_nonneg (mbi_sup_nonneg _) (mbi_sup_nonneg _)
  have hH0 : 0 ≤ H := le_trans hsg0 (add_le_add hs1 hs2)
  have hS0 : 0 ≤ supNormGam φ + supNormGam ψ := add_nonneg (mbi_sup_nonneg _) (mbi_sup_nonneg _)
  have hA' : supNormGam φ + supNormGam ψ ≤ CA' * H :=
    calc _ ≤ CA * (supNormGam g1 + supNormGam g2) := hA
      _ ≤ CA' * (supNormGam g1 + supNormGam g2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsg0
      _ ≤ CA' * H := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (le_max_right _ _)
  calc holderNorm1 f α φ + holderNorm0 f α ψ
      ≤ CB * (supNormGam φ + supNormGam ψ + H) := by simpa [H, add_assoc] using hB
    _ ≤ CB' * (supNormGam φ + supNormGam ψ + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ CB' * (CA' * H + H) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    _ = CB' * (CA' + 1) * H := by ring
