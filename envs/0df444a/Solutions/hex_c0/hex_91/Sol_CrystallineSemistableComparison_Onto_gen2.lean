-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.gen2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:39.818035+00:00
-- url     : https://prove2.me/submissions/b082bab0-5497-4afa-8cce-139b3f55e24c

import Mathlib
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
import Theorems.hex_cf.hex_7e.Thm_CrystallineSemistableComparison_Onto_sum_coord_basis_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {K C V₁ V₂ W₁ W₂ : Type*} [Field K] [CommRing C] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂] (κ : K →+* C) (h₁ : Module.Dual K V₁ →+ C) (h₁' : Module.Dual K W₁ →+ C) (h₂ : Module.Dual K V₂ →+ C) (h₂' : Module.Dual K W₂ →+ C) (l₁ : ∀ (k : K) φ, h₁ (k • φ) = κ k * h₁ φ) (l₁' : ∀ (k : K) φ, h₁' (k • φ) = κ k * h₁' φ) (l₂ : ∀ (k : K) φ, h₂ (k • φ) = κ k * h₂ φ) (l₂' : ∀ (k : K) φ, h₂' (k • φ) = κ k * h₂' φ) (ι₁ : W₁ →ₗ[K] V₁) (ι₂ : W₂ →ₗ[K] V₂) (n₁ : ∀ F, h₁ F = h₁' (F ∘ₗ ι₁)) (n₂ : ∀ F, h₂ F = h₂' (F ∘ₗ ι₂)) (B : V₁ →ₗ[K] V₂ →ₗ[K] K) {m₁ m₂ k₁ k₂ : ℕ} (B₁ : Module.Basis (Fin m₁) K V₁) (B₂ : Module.Basis (Fin m₂) K V₂) (b₁ : Module.Basis (Fin k₁) K W₁) (b₂ : Module.Basis (Fin k₂) K W₂) : ∑ σ, ∑ σ', h₁ (B₁.coord σ) * h₂ (B₂.coord σ') * κ (B (B₁ σ) (B₂ σ')) = ∑ s, ∑ s', h₁' (b₁.coord s) * h₂' (b₂.coord s') * κ (B (ι₁ (b₁ s)) (ι₂ (b₂ s'))) := by
  calc ∑ σ, ∑ σ', h₁ (B₁.coord σ) * h₂ (B₂.coord σ') * κ (B (B₁ σ) (B₂ σ'))
      = ∑ σ, h₁ (B₁.coord σ) * h₂ (B (B₁ σ)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← sum_coord_basis_dual κ h₂ l₂ B₂ (B (B₁ σ)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ' _ => ?_
        ring
    _ = ∑ σ, ∑ s', h₁ (B₁.coord σ) * h₂' (b₂.coord s') * κ (B (B₁ σ) (ι₂ (b₂ s'))) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [n₂, ← sum_coord_basis_dual κ h₂' l₂' b₂ (B (B₁ σ) ∘ₗ ι₂), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        simp only [LinearMap.comp_apply]
        ring
    _ = ∑ s', h₂' (b₂.coord s') * h₁ (B.flip (ι₂ (b₂ s'))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← sum_coord_basis_dual κ h₁ l₁ B₁ (B.flip (ι₂ (b₂ s'))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [LinearMap.flip_apply]
        ring
    _ = ∑ s', ∑ s, h₁' (b₁.coord s) * h₂' (b₂.coord s') * κ (B (ι₁ (b₁ s)) (ι₂ (b₂ s'))) := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [n₁, ← sum_coord_basis_dual κ h₁' l₁' b₁ (B.flip (ι₂ (b₂ s')) ∘ₗ ι₁), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [LinearMap.comp_apply, LinearMap.flip_apply]
        ring
    _ = ∑ s, ∑ s', h₁' (b₁.coord s) * h₂' (b₂.coord s') * κ (B (ι₁ (b₁ s)) (ι₂ (b₂ s'))) :=
        Finset.sum_comm
end CrystallineSemistableComparison.Onto
