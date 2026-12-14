-- Prove2me | Theorems.hex_17.hex_47.Thm_NoLowDegTest_corollary_5_13
-- name    : NoLowDegTest.corollary_5_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:31.983996+00:00
-- url     : https://prove2.me/theorems/1747d5ab-e436-51b2-85a9-52e0d7488eca
-- title:
--   Corollary 5.13 — every pattern supported on an independent $U$ is correctable in $\mathrm{RM}_q[m,m(q-1)-(2d+2)]$
-- statement:
--   Let $q$ be prime, $m,d\in\mathbb N$ and $U\subseteq\mathbb F_q^m$ with $|U|=t$ such that the columns of $U^d$ are linearly independent. Then every error pattern $e$ supported on $U$ is correctable in $\mathrm{RM}_q[m,m(q-1)-(2d+2)]$: every $e'\ne e$ in the coset $e+\mathrm{RM}_q[m,m(q-1)-(2d+2)]$ has larger Hamming weight.
--
--   Differences from the source:
--   - reading: "correctable in RM_q[m, m(q−1) − (2d+2)]"; the proof says the syndrome determines e "among all error patterns of weight at most t" → e is the unique minimum-weight word of its coset (wt e < wt e′ for every other e′ in the coset); reason: the standard notion; the weight-≤t reading is false for sub-supports: e = 0 is supported on U, and for q = 2, d = 1, m ≥ 15 and 16 affinely independent points, a weight-16 codeword of RM_2[m, m − 4] lies in the coset of 0. Lemma 5.12 applied to supp(e) gives the standard reading
--   - encoding: degree m(q−1) − (2d+2) → an integer degree; a negative degree gives the zero code; reason: no truncated subtraction; for a negative degree every pattern is trivially correctable
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Corollary 5.13, p. 29

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Corollary 5.13, arXiv:2608.00265v1, p. 29 (generalization of [ASW15, Theorem 6.13]): let
`U ⊆ F_q^m` with `|U| = t` and the columns of `U^d` linearly independent. Then every error pattern
supported on `U` is correctable in `RM_q[m, m(q−1) − (2d+2)]`: it is the unique minimum-weight word
of its coset. -/
theorem corollary_5_13 {m q : ℕ} [Fact q.Prime] (d : ℕ) (U : Finset (Fin m → ZMod q))
    (hU : LinearIndependent (ZMod q) (fun u : U => column m q d (u : Fin m → ZMod q))) :
    ∀ e : (Fin m → ZMod q) → ZMod q, (∀ x, x ∉ U → e x = 0) →
      ∀ e' : (Fin m → ZMod q) → ZMod q,
        e' - e ∈ RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) → e' ≠ e → wt e < wt e' := by sorry

end NoLowDegTest
