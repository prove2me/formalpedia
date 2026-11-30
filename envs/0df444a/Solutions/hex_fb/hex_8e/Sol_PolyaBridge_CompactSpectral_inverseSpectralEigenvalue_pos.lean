-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:38.760156+00:00
-- url     : https://prove2.me/submissions/ea79eace-8cbc-4a49-aae8-a63508348e27

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
public import Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CompactSpectral
theorem _root_.solution {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j : ℕ} (hj : 0 < j) :
    0 < inverseSpectralEigenvalue T j :=
  ENNReal.ofReal_pos.mpr
    (one_div_pos.mpr (spectralEigenvalue_pos hCompact hSymmetric hPositive hInfinite hj))
end PolyaBridge.CompactSpectral
