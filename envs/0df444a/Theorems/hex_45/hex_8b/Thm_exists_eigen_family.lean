-- Prove2me | Theorems.hex_45.hex_8b.Thm_exists_eigen_family
-- name    : exists_eigen_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:52.735434+00:00
-- url     : https://prove2.me/theorems/458b7aa8-cf02-5b60-8cab-2c08d62dd1f1
-- title:
--   exists eigen family: exists eigen family
-- statement:
--   **Successive maximizers of the Rayleigh quotient** of a compact symmetric operator. Either
--   `n` eigenpairs with positive eigenvalues are produced, or the construction stops at some `m < n` because the quadratic form
--   is nonpositive on the orthogonal complement of the first `m` eigenvectors.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8789-L8885
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8789-L8885

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem exists_eigen_family {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (n : ℕ) :
    ∃ (m : ℕ) (e : ℕ → H) (μ : ℕ → ℝ), m ≤ n ∧
      (∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0) ∧
      (∀ i < m, T (e i) = μ i • e i ∧ 0 < μ i) ∧
      (∀ i < m, ∀ x, (∀ l < i, ⟪e l, x⟫_ℝ = 0) → ⟪T x, x⟫_ℝ ≤ μ i * ‖x‖ ^ 2) ∧
      (m < n → ∀ x, (∀ l < m, ⟪e l, x⟫_ℝ = 0) → ⟪T x, x⟫_ℝ ≤ 0) := by sorry
