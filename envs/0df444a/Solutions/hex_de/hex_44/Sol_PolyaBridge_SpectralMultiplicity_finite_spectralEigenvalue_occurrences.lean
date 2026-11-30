-- Prove2me | solution 1 for PolyaBridge.SpectralMultiplicity.finite_spectralEigenvalue_occurrences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:06.038132+00:00
-- url     : https://prove2.me/submissions/951df49b-2943-47ff-9935-9a3a2829a2a5

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_c0.hex_5b.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_mem_threshold_iff
public import Theorems.hex_6b.hex_e3.Thm_PolyaBridge_SpectralDiscrete_finite_spectralThreshold_indices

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
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PolyaBridge PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
namespace PolyaBridge.SpectralMultiplicity
theorem _root_.solution {μ : ℝ} (hμ : 0 < μ) :
    Set.Finite {j : ℕ | 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ} := by
  apply (SpectralDiscrete.finite_spectralThreshold_indices hCompact hμ).subset
  intro j hj
  obtain ⟨f⟩ := CompactSpectral.exists_positive_eigenfamily
    hCompact hSymmetric hPositive hInfinite j
  apply (f.mem_threshold_iff hj.1).mpr
  exact ⟨hμ, hj.2.ge⟩
end PolyaBridge.SpectralMultiplicity
