-- Prove2me | Theorems.hex_1a.hex_ca.Thm_NullConeAppendixE_finite_closed_contractions
-- name    : NullConeAppendixE.finite_closed_contractions
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:50:13.351357+00:00
-- url     : https://prove2.me/theorems/1aca5266-17ee-5db1-8e34-6b8e455a4de2
-- title:
--   Finite closed contractions in a bounded-boost sector
-- statement:
--   Let $H,K$ be complex Hilbert spaces and $C:H\to K$ a contraction. For a Hilbert basis $(e_i)$ of $H$, assume $\|Ce_i\|^2\ge m>0$ uniformly. On a finite label cut $P$, let $Z_1(P)=\sum_{i\in P}\|Ce_i\|^2$ and $Z_2(P)=\sum_{i,j\in P}|\langle Ce_i,Ce_j\rangle|^2$. Suppose the exact and regular-saddle masses obey
--
--   $$
--   Z_1(P)\le K_1 U(P),\qquad k_2 V(P)\le Z_2(P),\qquad
--   \rho U(P)^2\le V(P)
--   $$
--
--   on every nonempty finite cut, where $U,V$ are real-valued functions on finite cuts and $K_1,k_2,\rho>0$ are independent of the cut. Then for every Hilbert basis $(b_j)$ of $H$ and every bounded complex-linear operator $A$ on $H$, the diagonal is absolutely summable and
--
--   $$
--   \sum_j |\langle b_j,A b_j\rangle|
--       \le \frac{K_1^2}{k_2\rho m}\|A\|.
--   $$
--
--   For the application to Appendix E, the comparisons must be derived independently for the exact physical cap and the allowed closed contractions identified with ordinary operator traces.
-- source:
--   V. Chandrasekaran, arXiv:2611.34924v1, Appendix E.1 condition 5, Eqs. (E.4)–(E.5), and the bounded-boost sector at Eq. (E.17). Open route via the exact and regular comparisons of Eqs. (D.47)–(D.49). https://arxiv.org/html/2611.34924v1#A5.E17

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

theorem NullConeAppendixE.finite_closed_contractions
    {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [DecidableEq ι]
    (e : HilbertBasis ι ℂ H) (C : H →L[ℂ] K) {m K₁ k₂ ρ : ℝ}
    (hm : 0 < m) (hK : 0 < K₁) (hk : 0 < k₂) (hρ : 0 < ρ)
    (contractive : ‖C‖ ≤ 1) (weight_floor : ∀ i, m ≤ ‖C (e i)‖ ^ 2)
    (U V : Finset ι → ℝ) :
    let Z₁ : Finset ι → ℝ := fun P => ∑ i ∈ P, ‖C (e i)‖ ^ 2
    let Z₂ : Finset ι → ℝ := fun P =>
      ∑ i ∈ P, ∑ j ∈ P, ‖inner ℂ (C (e i)) (C (e j))‖ ^ 2
    (∀ P : Finset ι, P.Nonempty →
      Z₁ P ≤ K₁ * U P ∧ k₂ * V P ≤ Z₂ P ∧ ρ * (U P) ^ 2 ≤ V P) →
    ∀ {κ : Type*} (b : HilbertBasis κ ℂ H) (A : H →L[ℂ] H),
      Summable (fun i => ‖inner ℂ (b i) (A (b i))‖) ∧
        (∑' i, ‖inner ℂ (b i) (A (b i))‖) ≤
          (K₁ ^ 2 / (k₂ * ρ * m)) * ‖A‖ := by sorry
