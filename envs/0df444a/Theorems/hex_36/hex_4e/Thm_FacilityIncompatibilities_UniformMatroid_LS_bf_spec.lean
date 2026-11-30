-- Prove2me | Theorems.hex_36.hex_4e.Thm_FacilityIncompatibilities_UniformMatroid_LS_bf_spec
-- name    : FacilityIncompatibilities.UniformMatroid.LS.bf_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:29.404287+00:00
-- url     : https://prove2.me/theorems/364eb79b-4187-5d6b-95a5-6f16ff5d17c4
-- title:
--   Bellman–Ford in the evaluation algorithm
-- statement:
--   For the exchange graph of one augmentation step of the evaluation algorithm (client nodes $0,\dots,n-1$, exchange arcs $a\to b$ of weight $W(a,b)=(n+3)\,\mathrm{rc}(a,b)+1$, and terminal arcs $a\to i$ of weight $(n+3)\,\mathrm{rc}(a,i)+1$), the vector $\delta$ and terminal value $\Delta$ returned by `bf` after $n+2$ Bellman–Ford rounds from the new client $u$ (which is unassigned) satisfy:
--
--   1. $\delta_u=0$, all values are at most the sentinel `infD`, and $\Delta<$ `infD`;
--   2. the fixpoint inequalities $\delta_b\le\delta_a+W(a,b)$ and $\Delta\le\delta_a+W(a,i)$ for every arc;
--   3. every finite $\delta_b$ with $b\ne u$, and $\Delta$, is attained by a tight arc from some $\delta_a$.
--
--   Hence $\delta$ are exact shortest-path distances, which the evaluation algorithm uses for its price update and its augmenting path.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; evaluation of A(X) (Lemma 7)

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem bf_spec (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (hu : u < pr.n) (hsu : sat pr.m sig u = pr.m + 1) :
    let r := bf pr u X sig p ans
    r.1.length = pr.n ∧
    (∀ b < pr.n, r.1.getD b 0 ≤ infD pr p) ∧ r.2 < infD pr p ∧
    r.1.getD u 0 = 0 ∧
    (∀ a < pr.n, ∀ b < pr.n, exch pr u sig ans a b = true →
      r.1.getD b 0 ≤ r.1.getD a 0 + wEx pr sig p a b) ∧
    (∀ a < pr.n, ∀ i ≤ pr.m, free pr u X sig ans a i = true →
      r.2 ≤ r.1.getD a 0 + wFr pr p a i) ∧
    (∀ b < pr.n, r.1.getD b 0 < infD pr p → b ≠ u →
      ∃ a < pr.n, exch pr u sig ans a b = true ∧ r.1.getD a 0 + wEx pr sig p a b = r.1.getD b 0) ∧
    (∃ a < pr.n, ∃ i ≤ pr.m, free pr u X sig ans a i = true ∧ r.1.getD a 0 + wFr pr p a i = r.2) := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
