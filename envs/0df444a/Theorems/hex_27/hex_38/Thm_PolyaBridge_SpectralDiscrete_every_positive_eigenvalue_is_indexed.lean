-- Prove2me | Theorems.hex_27.hex_38.Thm_PolyaBridge_SpectralDiscrete_every_positive_eigenvalue_is_indexed
-- name    : PolyaBridge.SpectralDiscrete.every_positive_eigenvalue_is_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:44.09067+00:00
-- url     : https://prove2.me/theorems/273803fa-799e-4f17-8bca-1c4e6dcac2f4
-- title:
--   Spectral Discrete: every positive eigenvalue is indexed
-- statement:
--   Every positive eigenvalue occurs in the threshold-indexed sequence.
--   No compatibility between choices of finite eigenfamilies is assumed.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6742-L6772
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6742-L6772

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

theorem PolyaBridge.SpectralDiscrete.every_positive_eigenvalue_is_indexed {μ : ℝ} (hμ : 0 < μ)
    {x : H} (hx : x ≠ 0) (hTx : T x = μ • x) :
    ∃ j : ℕ, 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ := by sorry
