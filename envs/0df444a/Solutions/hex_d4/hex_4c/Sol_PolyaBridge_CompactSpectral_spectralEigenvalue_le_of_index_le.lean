-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.spectralEigenvalue_le_of_index_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:57.057658+00:00
-- url     : https://prove2.me/submissions/43acdf9c-d1c9-4afe-a461-bdbb44951c9c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_fb.hex_57.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_last_isGreatest
public import Theorems.hex_b5.hex_fc.Thm_PolyaBridge_CompactSpectral_spectralThreshold_antitone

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
    spectralEigenvalue T k ≤ spectralEigenvalue T j := by
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hSymmetric hPositive hInfinite j
  obtain ⟨g⟩ := exists_positive_eigenfamily hCompact hSymmetric hPositive hInfinite k
  have hk : 0 < k := hj.trans_le hjk
  have hJBounded : BddAbove (SpectralThreshold T j) :=
    (f.last_isGreatest hj).isLUB.bddAbove
  exact csSup_le_csSup hJBounded (g.last_isGreatest hk).nonempty
    (spectralThreshold_antitone hjk)
end PolyaBridge.CompactSpectral
