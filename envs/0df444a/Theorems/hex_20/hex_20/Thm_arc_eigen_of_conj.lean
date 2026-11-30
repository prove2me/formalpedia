-- Prove2me | Theorems.hex_20.hex_20.Thm_arc_eigen_of_conj
-- name    : arc_eigen_of_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:40:42.981729+00:00
-- url     : https://prove2.me/theorems/202042a9-a195-58d2-9f1f-1d0b38aeac06
-- title:
--   arc eigen of conj: arc eigen of conj
-- statement:
--   If `U = R* V* R` with `R`, `V` unitary and `U - 1`
--   compact, and vectors `w_1, …, w_m` satisfy `-cot(α/2) ‖z - V z‖² < 2 Im ⟪z, V z⟫` for every
--   nonzero combination `z`, then `U` has `m` orthonormal eigenvectors with phases in `(α, 2π)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2793-L2846
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2793-L2846

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem arc_eigen_of_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R V : E →L[ℂ] E} (hR : R ∈ unitary (E →L[ℂ] E))
    (hV : V ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((star R * star V * R - 1 : E →L[ℂ] E) : E → E)) {α : ℝ}
    (hα : α ∈ Ioo 0 (2 * π)) {m : ℕ} (w : Fin m → E)
    (hkey : ∀ cc : Fin m → ℂ, cc ≠ 0 →
      -Real.cot (α / 2) * ‖(∑ i, cc i • w i) - V (∑ i, cc i • w i)‖ ^ 2 <
        2 * (⟪∑ i, cc i • w i, V (∑ i, cc i • w i)⟫_ℂ).im) :
    ∃ (u : Fin m → E) (θ : Fin m → ℝ), Orthonormal ℂ u ∧
      (∀ i, θ i ∈ Ioo α (2 * π)) ∧ ∀ i, (star R * star V * R) (u i) = exp (θ i * I) • u i := by sorry
