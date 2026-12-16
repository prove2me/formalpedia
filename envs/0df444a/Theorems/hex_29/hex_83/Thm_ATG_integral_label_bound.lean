-- Prove2me | Theorems.hex_29.hex_83.Thm_ATG_integral_label_bound
-- name    : ATG.integral_label_bound
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-16T01:07:18.724168+00:00
-- url     : https://prove2.me/theorems/29837936-beb6-51b5-950f-50bfa0ce2560
-- title:
--   Price of an integer tensor approximating binary triangle labels up to scale
-- statement:
--   At finitely many triples of points $(x_i,y_i,z_i)$ in the plane, put independent shared labels from finite abelian groups $A_i$ of exponent dividing two. Write $Y$ for the product of their equality tensors and set
--
--   $$
--   C=\sum_i \frac{|x_i-y_i|+|y_i-z_i|+|z_i-x_i|}{2}\log_2|A_i|.
--   $$
--
--   Assume a common label can be supplied to any finite family of sites in this layout at asymptotic cost at most $100$ per bit. Let $V$ be a tensor of ordinary integer entries on the same registers. If some $a\in\mathbb C$ satisfies
--
--   $$
--   4\|aV-Y\|_2^2\leq \|Y\|_2^2,
--   $$
--
--   then every asymptotic tensor-network price bound $\mathrm{TP}(V,p)$ satisfies
--
--   $$
--   p>C-10000.
--   $$
--
--   Here $\|\cdot\|_2$ is the unnormalized Euclidean norm of all entries, and $\mathrm{TP}$ permits a subexponential sum of wire supplies in large powers. The fixed loss is independent of the label sizes and magnitudes of the integers.
-- source:
--   Derived here for Proposition 37 (https://prove2.me/theorems/b2dadbb8-c708-556a-97d6-a8bce0dc3ef1) from OpenAI, Arithmetic tensor geometry, Lean formalization, Tensor.Robust.NoisyPrice.assemblyStep in https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean, using the scaled integral tensor argument in the accompanying proof. The scalar rounding step and this corollary are separate from the upstream statement.

import Definitions.hex_32.hex_c7.Def_OAIQ843VT009

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Classical

theorem ATG.integral_label_bound {b : Book} {U : b.Index → ℂ}
    (binary : ∀ (i : b.I) (a : (b.lab i).A), a + a = 0)
    (width : Width b.layout.supp 100)
    (error : 4 * ∑ x, ‖U x - b.tensor x‖ ^ 2 ≤ ∑ x, ‖b.tensor x‖ ^ 2)
    {V : b.Index → ℂ} (integer : ∀ x, ∃ k : ℤ, V x = k)
    (a : ℂ) (scale : U = a • V)
    {p : ℝ} (price : TP b.layout V p) : b.cost - 10000 < p := by sorry
