-- Prove2me | Theorems.hex_10.hex_31.Thm_WeilConjectures_TraceFormula_MatCx_sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo
-- name    : WeilConjectures.TraceFormula.MatCx.sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-26T05:37:41.948398+00:00
-- url     : https://prove2.me/theorems/1031836f-5876-4134-bd44-cef7c8db7b55
-- title:
--   Hopf trace formula for a bounded complex of matrices over a field: $\sum_i(-1)^i\operatorname{tr}(\varphi^i)=\sum_i(-1)^i\operatorname{tr}\big(H^i(\varphi)\big)$
-- statement:
--   Let $K$ be a field, $N\ge 0$, and $C$ a matrix complex of ranks $r$ over $K$ (see `WeilConjectures_TraceFormula_MatrixComplex`) with $r_i=0$ for all $i>N$: matrices $d^i\in M_{r_{i+1}\times r_i}(K)$ with $d^{i+1}d^i=0$, and cohomology $H^i(C)=\ker d^i/\operatorname{im}d^{i-1}$. Let $\varphi=(\varphi^i)_i$ be an endomorphism of $C$, i.e. $\varphi^i\in M_{r_i}(K)$ with $\varphi^{i+1}d^i=d^i\varphi^i$, and $H^i(\varphi)$ the induced endomorphism of the finite-dimensional $K$-vector space $H^i(C)$. Then
--   $$\sum_{i=0}^{N}(-1)^i\operatorname{tr}(\varphi^i)=\sum_{i=0}^{N}(-1)^i\operatorname{tr}\big(H^i(\varphi)\mid H^i(C)\big).$$
--
--   This is the Hopf trace formula: the alternating sum of the traces of an endomorphism of a bounded complex of finite-dimensional vector spaces can be computed on cohomology. It is the step that turns a trace computed on a perfect complex into a trace on cohomology groups.
-- source:
--   E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §4, p. 170 ($\operatorname{Tr}(\phi)=\sum_\nu(-1)^\nu\operatorname{Tr}H^\nu(\phi)$ for an endomorphism of a perfect complex); P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.3, (4.3.1), pp. 91–92, and the first equality of 4.13, p. 99. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex

open WeilConjectures
open WeilConjectures.TraceFormula
open MatCx
open Matrix
universe u v
variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)
variable {C}
variable {S : Type v} [CommRing S] (f : R →+* S)
variable {f} {C' : MatCx S r}
variable {K : Type u} [Field K] {C : MatCx K r} {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K}

theorem WeilConjectures.TraceFormula.MatCx.sum_neg_one_pow_mul_trace_eq_sum_neg_one_pow_mul_trace_Hendo (hφ : C.IsEndo φ) (N : ℕ) (hN : ∀ i, N < i → r i = 0) :
    ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i * Matrix.trace (φ i) =
      ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i * LinearMap.trace K (C.H i) (Hendo hφ i) := by sorry
