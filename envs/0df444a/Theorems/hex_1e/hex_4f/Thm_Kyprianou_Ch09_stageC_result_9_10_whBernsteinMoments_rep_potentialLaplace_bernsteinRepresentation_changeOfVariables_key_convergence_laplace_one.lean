-- Prove2me | Theorems.hex_1e.hex_4f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_one
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T22:47:13.014482+00:00
-- url     : https://prove2.me/theorems/1e4f2185-0de0-55b5-86aa-1c65c4042b03
-- title:
--   KEY-CONV sub-leaf CONV-LAP1: the theta = 1 Laplace sum of the Post-Widder weights is exact in m
-- statement:
--   KEY-CONV sub-leaf CONV-LAP1: the $\theta = 1$ case of the Laplace convergence in KEY-CONV (Post–Widder convergence leaf of the Bernstein extension build) is an exact identity in $m$. Write $w^x_m k = \binom{m}{k} \sum_{i=0}^{m-k} (-1)^i \binom{m-k}{i} f(x + k + i)$ for the Post–Widder weight of a function $f : \mathbb{R} \to \mathbb{R}$ at base point $x$ (the $m$-th forward difference of step $1$ of $f$ at $x + k$, times $\binom{m}{k}$). Then for every $m \geq 1$,
--   $$\sum_{k=0}^{m} w^x_m k \cdot \frac{k}{m} = f(x + 1).$$
--   The proof is pure algebra and needs no hypothesis on $f$: the $k = 0$ summand vanishes (factor $0/m$), and for $k = J + 1$ the absorption identity $(m) \binom{m-1}{J} = (J+1) \binom{m}{J+1}$ (at $m = M + 1$) turns $\binom{m}{J+1} \cdot \frac{J+1}{m}$ into $\binom{M}{J}$, while the inner difference sum at $x + J + 1$ is the $J$-th difference sum of the shifted sequence $b_j = f(x + j + 1)$; binomial inversion (the mass identity $\sum_J \binom{M}{J} (\Delta^M b)_J = b_0$, proved in the same file) then gives $b_0 = f(x + 1)$. This is the $\theta = 1$ shadow of the general convergence $\sum_k w^x_m k \, (k/m)^{\theta} \to f(x + \theta)$ of sub-leaf CONV-LAPCONV, and it is exact because the node function $t \mapsto t$ is a polynomial of degree one, for which the binomial transform terminates.
--
--   Formalization Note: all sums are over `Finset.range`; the weight is written out in full to match the $\gamma_{x,m}$ weights of KEY-SHIFT/KEY-PW verbatim; the mass identity is included in the file as a helper lemma (namespace `Kyprianou.Ch09`), hypothesis-free.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-LAP1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_one :
  ∀ (f : ℝ → ℝ) (x : ℝ) (m : ℕ), 1 ≤ m →
    ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
      (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m)
    = f (x + 1) := by
  sorry

end Kyprianou.Ch09
