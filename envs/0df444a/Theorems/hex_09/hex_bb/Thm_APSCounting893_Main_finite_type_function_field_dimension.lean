-- Prove2me | Theorems.hex_09.hex_bb.Thm_APSCounting893_Main_finite_type_function_field_dimension
-- name    : APSCounting893.Main.finite_type_function_field_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:56:08.088158+00:00
-- url     : https://prove2.me/theorems/09bbb3e6-e10f-55c3-9e13-62839b4d0006
-- title:
--   The dimension equation for a finite-type domain inside a function-field tower
-- statement:
--   Let $k$ be any field and let $B$ be a finitely generated integral $k$-algebra. Let $L=\operatorname{Frac}(B)$, with its compatible $k$-algebra structure, and let $E$ be a field extension of $L$ compatible with $k$. If $\operatorname{trdeg}_k E=n$ is finite, then
--   $$
--   \dim B+\operatorname{trdeg}_L E=n.
--   $$
--   Dimension is the actual Krull dimension of B. The transcendence degree is converted into the extended natural numbers in the displayed sum, and the equality in particular makes both summands finite. This is the dimension-and-function-field tower equation used when replacing the characteristic-zero Jacobian computation by the generic-fiber method. It holds in every characteristic and does not assume separability.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, first bullet, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The algebraic dimension equation underlying generic-fiber dimension subtraction; Stacks Project, Tags 030H (transcendence-degree tower formula) and 00P0 (dimension of finite-type domains over a field), https://stacks.math.columbia.edu/tag/030H and https://stacks.math.columbia.edu/tag/00P0.

import Mathlib
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.finite_type_function_field_dimension
    (k B L E : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra k L] [IsScalarTower k B L] [Field E] [Algebra k E] [Algebra L E]
    [IsScalarTower k L E] (n : ℕ) (hE : Algebra.trdeg k E=(n : Cardinal)) :
    ringKrullDim B+(Cardinal.toENat (Algebra.trdeg L E) : WithBot ℕ∞)=n := by sorry
