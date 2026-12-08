-- Prove2me | Theorems.hex_1c.hex_48.Thm_NoLowDegTest_theorem_1_6
-- name    : NoLowDegTest.theorem_1_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:32.776908+00:00
-- url     : https://prove2.me/theorems/1c48805d-b4d4-5afd-9349-2de27e96b357
-- title:
--   Theorem 1.6 — average-case decodability of $\mathrm{RM}_q[m,2d+1]^\perp$: $p^t_{\mathrm{decode}}\ge1-tq^{r-m}$
-- statement:
--   Let $q$ be a prime, $m,d\in\mathbb N$ and $C=\mathrm{RM}_q[m,2d+1]\subseteq\mathbb F_q^{\mathbb F_q^m}$. Let $0\le r\le m$ and let $t\le D_{d,q}(r)$ be a positive integer. Then, with $e_t\sim\mathcal E^t_{q^m,q}$,
--   $$p^t_{\mathrm{decode}}(C^\perp)\ge1-tq^{r-m}.$$
--
--   Differences from the source:
--   - encoding: p^t_decode(V) = Σ_s max_{x : Px = s} Pr[e_t = x] for a parity-check matrix P of V (Definition 3.1) → Σ_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|; reason: the syndrome classes of P are the cosets of V = ker P, each summed |V| times; the value does not depend on P
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 1.6, p. 6

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Theorem 1.6, arXiv:2608.00265v1, p. 6 (average-case decodability of the Reed–Muller code): let
`q` be prime, `C = RM_q[m, 2d+1]`, `0 ≤ r ≤ m`, and `t ≤ D_{d,q}(r)` a positive integer. Then
`p^t_decode(C^⊥) ≥ 1 − tq^{r−m}` (`e_t ∼ E^t_{q^m,q}`). -/
theorem theorem_1_6 {m q : ℕ} [Fact q.Prime] (d r t : ℕ) (hr : r ≤ m) (ht1 : 1 ≤ t)
    (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      pDecode t (dualCode (RM q m ((2 * d + 1 : ℕ) : ℤ))) := by sorry

end NoLowDegTest
