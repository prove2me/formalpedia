-- Prove2me | Theorems.hex_3e.hex_ff.Thm_PolyaBridge_SpectralDiscrete_inverseSpectralEigenvalue_tendsto_top
-- name    : PolyaBridge.SpectralDiscrete.inverseSpectralEigenvalue_tendsto_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:37:03.396677+00:00
-- url     : https://prove2.me/theorems/3eff1c26-0fb7-599f-bd0f-731a6e5b7c5f
-- title:
--   Spectral Discrete: inverse Spectral Eigenvalue tendsto top
-- statement:
--   The spectral reciprocals diverge to infinity, in the extended nonnegative reals.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6732-L6738
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6732-L6738

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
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

theorem PolyaBridge.SpectralDiscrete.inverseSpectralEigenvalue_tendsto_top :
    Tendsto (CompactSpectral.inverseSpectralEigenvalue T) atTop (𝓝 (⊤ : ENNReal)) := by sorry
