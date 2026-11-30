-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.eigenvalue_iff_indexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:44.987716+00:00
-- url     : https://prove2.me/submissions/70f45ba8-3dac-4f36-8aa2-197a76978729

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a0.hex_d0.Thm_PolyaBridge_CompactSpectral_exists_eigenvector_at_spectralEigenvalue
public import Theorems.hex_27.hex_38.Thm_PolyaBridge_SpectralDiscrete_every_positive_eigenvalue_is_indexed

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
namespace PolyaBridge.SpectralDiscrete
theorem _root_.solution {μ : ℝ} (hμ : 0 < μ) :
    (∃ x : H, x ≠ 0 ∧ T x = μ • x) ↔
      ∃ j : ℕ, 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ := by
  constructor
  · rintro ⟨x, hx, hTx⟩
    exact every_positive_eigenvalue_is_indexed
      hCompact hSymmetric hPositive hInfinite hμ hx hTx
  · rintro ⟨j, hj, hEq⟩
    obtain ⟨x, hxNorm, hTx⟩ := CompactSpectral.exists_eigenvector_at_spectralEigenvalue
      hCompact hSymmetric hPositive hInfinite hj
    refine ⟨x, ?_, ?_⟩
    · intro hx
      rw [hx, norm_zero] at hxNorm
      norm_num at hxNorm
    · simpa only [hEq] using hTx
end PolyaBridge.SpectralDiscrete
