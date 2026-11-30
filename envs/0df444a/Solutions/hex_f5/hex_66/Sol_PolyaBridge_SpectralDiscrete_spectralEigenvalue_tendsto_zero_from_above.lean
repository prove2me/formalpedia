-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.spectralEigenvalue_tendsto_zero_from_above
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:02.43851+00:00
-- url     : https://prove2.me/submissions/3cbc4660-4347-43b1-8f0b-6aff0110daa9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
public import Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos
public import Theorems.hex_d3.hex_c3.Thm_PolyaBridge_SpectralDiscrete_spectralEigenvalue_tendsto_zero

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
    Tendsto (CompactSpectral.spectralEigenvalue T) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨spectralEigenvalue_tendsto_zero hCompact hSymmetric hPositive hInfinite, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  exact CompactSpectral.spectralEigenvalue_pos
    hCompact hSymmetric hPositive hInfinite (by omega : 0 < j)
end PolyaBridge.SpectralDiscrete
