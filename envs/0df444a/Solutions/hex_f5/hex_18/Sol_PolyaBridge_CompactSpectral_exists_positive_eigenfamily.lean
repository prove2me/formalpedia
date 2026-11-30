-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.exists_positive_eigenfamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:38.678894+00:00
-- url     : https://prove2.me/submissions/39158d2a-5d89-47be-aa4d-5e53cf4fb25e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_0c.hex_53.Thm_PolyaBridge_CompactSpectral_exists_nonzero_orthogonal
public import Theorems.hex_45.hex_8b.Thm_exists_eigen_family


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
    (hInfinite : ¬ Module.Finite ℝ H) (n : ℕ) :
    Nonempty (PositiveEigenFamily T n) := by
  obtain ⟨m, e, μ, hmn, horth, heig, hmax, hstop⟩ :=
    _root_.exists_eigen_family hCompact hSymmetric n
  have hnm : n ≤ m := by
    by_contra hnm
    have hmn' : m < n := Nat.lt_of_not_ge hnm
    obtain ⟨x, hx0, hxorth⟩ := exists_nonzero_orthogonal hInfinite e m
    exact (not_lt_of_ge (hstop hmn' x hxorth)) (hPositive x hx0)
  have hmn_eq : m = n := le_antisymm hmn hnm
  subst m
  exact ⟨
    { vectors := e
      values := μ
      orthogonal := horth
      eigenvector := fun i hi => (heig i hi).1
      positive := fun i hi => (heig i hi).2
      maximal := hmax }⟩
end PolyaBridge.CompactSpectral
