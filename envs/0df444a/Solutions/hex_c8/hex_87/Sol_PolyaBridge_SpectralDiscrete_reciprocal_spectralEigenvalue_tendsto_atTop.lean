-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.reciprocal_spectralEigenvalue_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:10.658602+00:00
-- url     : https://prove2.me/submissions/3287199f-4d26-464e-b436-056eee4df8cf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_66.Thm_PolyaBridge_SpectralDiscrete_spectralEigenvalue_tendsto_zero_from_above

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
theorem _root_.solution :
    Tendsto (fun j => (CompactSpectral.spectralEigenvalue T j)⁻¹) atTop atTop :=
  (spectralEigenvalue_tendsto_zero_from_above
    hCompact hSymmetric hPositive hInfinite).inv_tendsto_nhdsGT_zero
end PolyaBridge.SpectralDiscrete
