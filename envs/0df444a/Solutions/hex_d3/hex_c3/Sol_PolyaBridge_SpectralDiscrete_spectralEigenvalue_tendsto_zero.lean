-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.spectralEigenvalue_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:30.350153+00:00
-- url     : https://prove2.me/submissions/0d884803-2e1c-4e22-b3cb-385c6d067948

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
public import Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos
public import Theorems.hex_4f.hex_8e.Thm_PolyaBridge_SpectralDiscrete_eventually_spectralEigenvalue_lt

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
    Tendsto (CompactSpectral.spectralEigenvalue T) atTop (𝓝 (0 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    exact ha.trans (CompactSpectral.spectralEigenvalue_pos
      hCompact hSymmetric hPositive hInfinite (by omega : 0 < j))
  · intro b hb
    exact eventually_spectralEigenvalue_lt hCompact hSymmetric hPositive hInfinite hb
end PolyaBridge.SpectralDiscrete
