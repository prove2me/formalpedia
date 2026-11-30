-- Prove2me | Theorems.hex_2b.hex_ee.Thm_NullConeCornerGluing_weighted_cell_averaging_kernel
-- name    : NullConeCornerGluing.weighted_cell_averaging_kernel
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:06:54.739319+00:00
-- url     : https://prove2.me/theorems/2bee3589-26af-5f80-a8bb-2cafe245653d
-- title:
--   A finite-cell corner matching kernel, its action and its exact squared norm
-- statement:
--   Let $A_1,\ldots,A_N$ be disjoint measurable cells of positive finite measure and $w_i$ complex weights. Set $K(x,y)=w_i/\mu(A_i)$ on $A_i\times A_i$ and zero outside those squares. This is a square-integrable kernel on the product measure. For $x\in A_i$ it sends a function integrable on the cell to $w_i$ times its cell average. Its squared kernel norm is exactly $\sum_i|w_i|^2$. With all weights one, it implements diagonal identification on cell-constant data and attains the lower bound of one unit of squared norm per cell. This is a finite resolution model of the pure-corner matching rule. Identification with a four-dimensional physical cap requires additional input.
-- source:
--   Finite-cell regularization constructed here from the formal diagonal in Luca Ciambelli and Marc S. Klinger, Quantization of Gravity on Null Hypersurfaces, §5.2, Eq. (123), https://arxiv.org/html/2607.07785#S5.E123. Companion lower bound: https://prove2.me/theorems/5a4b151a-916e-5771-8c0e-a4b8a9cc377f. Application target: https://arxiv.org/html/2611.34924v1#S5.E38.

import Mathlib

open MeasureTheory
open scoped BigOperators

theorem NullConeCornerGluing.weighted_cell_averaging_kernel
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {n : ℕ} (cell : Fin n → Set α)
    (meas : ∀ i, MeasurableSet (cell i))
    (disj : Pairwise fun i j => Disjoint (cell i) (cell j))
    (pos : ∀ i, 0 < μ.real (cell i)) (w : Fin n → ℂ) :
    let block := fun i => cell i ×ˢ cell i
    let c := fun i => w i / (μ.real (cell i) : ℂ)
    let K := fun z : α × α => ∑ i, (block i).indicator (fun _ => c i) z
    MemLp K 2 (μ.prod μ) ∧
    (∀ (i : Fin n) (x : α), x ∈ cell i → ∀ f : α → ℂ, IntegrableOn f (cell i) μ →
      (∫ y, K (x, y) * f y ∂μ) = c i * ∫ y in cell i, f y ∂μ) ∧
    (∫ z, ‖K z‖ ^ 2 ∂(μ.prod μ)) = ∑ i, ‖w i‖ ^ 2 := by sorry
