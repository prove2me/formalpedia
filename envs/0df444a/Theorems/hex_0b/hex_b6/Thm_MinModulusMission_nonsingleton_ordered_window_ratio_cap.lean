-- Prove2me | Theorems.hex_0b.hex_b6.Thm_MinModulusMission_nonsingleton_ordered_window_ratio_cap
-- name    : MinModulusMission.nonsingleton_ordered_window_ratio_cap
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T23:46:21.140445+00:00
-- url     : https://prove2.me/theorems/0bb6d2c1-fd85-4953-9963-de44ceafe535
-- title:
--   A limit for ordered-window certificates without singleton positive sides
-- statement:
--   Let a probability space choose ordered windows with endpoints
--   $$0\le L_3\le U_3\le L_2\le U_2\le L_1\le U_1\le L_0\le1.$$
--   For a pair of disjoint sets with positive-side size two and negative-side size $b$, define its normalized window mass by
--   $$R_b(L,U)=2^{2+b}\left[L^b(1-L)^2+\int_L^U b\,t^{b-1}(1-t)^2\,dt\right],$$
--   where for $b=0$ the integrand is defined as zero. Set
--   $$X_0=R_0(L_0,L_0),\quad X_1=R_1(L_1,U_1),\quad X_2=R_2(L_2,U_2),\quad X_3=R_3(L_3,U_3).$$
--   If these four random variables are integrable and $c\le\mathbb E X_b$ for every $b\in\{0,1,2,3\}$, then
--   $$c\le\frac{1366}{1215}<\frac{15}{13}.$$
--
--   Thus even after singleton positive sets are excluded, arbitrary probability mixtures of ordered windows cannot give a uniform normalized type ratio as large as $15/13$. That ratio is required to recover the full binary modulus bound from one top direction at cycle length four through the full ambient-coset count. This is a limitation of this certificate method; it does not disprove a stronger blocking-family inequality or the min-modulus conjecture.
-- source:
--   New exact four-type obstruction. The formula is the standard ordered-window mass used in the accepted blocking bounds. No platform theorem or definition dependencies are required.

import Mathlib
open MeasureTheory

theorem MinModulusMission.nonsingleton_ordered_window_ratio_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (L3 U3 L2 U2 L1 U1 L0 : Ω → ℝ)
    (horder : ∀ x, 0 ≤ L3 x ∧ L3 x ≤ U3 x ∧ U3 x ≤ L2 x ∧ L2 x ≤ U2 x ∧
      U2 x ≤ L1 x ∧ L1 x ≤ U1 x ∧ U1 x ≤ L0 x ∧ L0 x ≤ 1) :
    let R := fun (b : ℕ) (L U : ℝ) => (2 : ℝ) ^ (2 + b) *
      (L ^ b * (1 - L) ^ 2 + ∫ t in L..U, (b : ℝ) * t ^ (b - 1) * (1 - t) ^ 2)
    MeasureTheory.Integrable (fun x => R 0 (L0 x) (L0 x)) μ →
    MeasureTheory.Integrable (fun x => R 1 (L1 x) (U1 x)) μ →
    MeasureTheory.Integrable (fun x => R 2 (L2 x) (U2 x)) μ →
    MeasureTheory.Integrable (fun x => R 3 (L3 x) (U3 x)) μ →
    ∀ c : ℝ,
      c ≤ (∫ x, R 0 (L0 x) (L0 x) ∂μ) →
      c ≤ (∫ x, R 1 (L1 x) (U1 x) ∂μ) →
      c ≤ (∫ x, R 2 (L2 x) (U2 x) ∂μ) →
      c ≤ (∫ x, R 3 (L3 x) (U3 x) ∂μ) → c ≤ 1366 / 1215 := by sorry
