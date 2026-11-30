-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_le_of_index_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:04.63137+00:00
-- url     : https://prove2.me/submissions/6335f800-63b8-48c3-88f9-7097c4d03882

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
public import Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos
public import Theorems.hex_d4.hex_4c.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_le_of_index_le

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
    (hInfinite : ¬ Module.Finite ℝ H) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    inverseSpectralEigenvalue T j ≤ inverseSpectralEigenvalue T k := by
  apply ENNReal.ofReal_le_ofReal
  exact one_div_le_one_div_of_le
    (spectralEigenvalue_pos hCompact hSymmetric hPositive hInfinite (hj.trans_le hjk))
    (spectralEigenvalue_le_of_index_le hCompact hSymmetric hPositive hInfinite hj hjk)
end PolyaBridge.CompactSpectral
