-- Prove2me | Theorems.hex_16.hex_d7.Thm_WernerNondistill_corollary_6_3
-- name    : WernerNondistill.corollary_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:22.38803+00:00
-- url     : https://prove2.me/theorems/16d79e40-6c39-517e-8962-30431655be41
-- title:
--   Corollary 6.3 — sharp traceless partial-trace inequality with coefficient $\frac12-\frac1m-\frac1n$
-- statement:
--   Let $m=\dim U$, $n=\dim V$. For every $C\in L(U\otimes V)$ with $\mathrm{rank}C\le2$,
--   $$\|\Pi^0_V(\mathrm{Tr}_UC)\|_2^2+\|\Pi^0_U(\mathrm{Tr}_VC)\|_2^2\le2\|C\|_2^2+\Big(\frac12-\frac1m-\frac1n\Big)|\mathrm{Tr}C|^2 .$$
--   If $m,n\ge2$, the two coefficients are jointly sharp: for every $a<2$ and every $b$ some traceless $C$ of rank at most two has left side $>a\|C\|_2^2+b|\mathrm{Tr}C|^2$; and for every $b<\frac12-\frac1m-\frac1n$ some $C$ of rank at most two has left side $>2\|C\|_2^2+b|\mathrm{Tr}C|^2$.
--
--   Differences from the source:
--   - reading: the two coefficients are jointly sharp → two clauses: no coefficient a < 2 works with any trace coefficient, already on traceless C; with 2 fixed no trace coefficient below ½ − 1/m − 1/n works; reason: the proof on p. 13: τ = 0 fixes 2, then τ ≠ 0 fixes the trace coefficient
--   - encoding: 1/m, 1/n with m = dim U, n = dim V → real division by the cardinalities (x/0 = 0); reason: for m = 0 or n = 0 the operator C is the empty matrix and both sides are 0, so no positivity hypothesis is needed
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 6.3, p. 12

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 6.3, p. 12: "(Sharp traceless partial-trace inequality). For every rank-at-most-two
`C ∈ L(U ⊗ V)`, `‖Π⁰_V(Tr_U C)‖₂² + ‖Π⁰_U(Tr_V C)‖₂² ≤ 2‖C‖₂² + (½ − 1/m − 1/n)|Tr C|²` (71). If
`m, n ≥ 2`, the two coefficients are jointly sharp." (`m = dim U`, `n = dim V`.)

"Jointly sharp" as in the proof (p. 13): `τ = 0` fixes the coefficient 2 (traceless `C`), then
`τ ≠ 0` fixes the trace coefficient.
-/

open Matrix
open WernerTwoCopy

namespace WernerNondistill

/-- **Corollary 6.3.** For every `C ∈ L(U ⊗ V)` of rank at most two,
`‖Π⁰_V(Tr_U C)‖₂² + ‖Π⁰_U(Tr_V C)‖₂² ≤ 2‖C‖₂² + (½ − 1/m − 1/n)|Tr C|²`; for `m, n ≥ 2` the two
coefficients are jointly sharp: no coefficient `a < 2` works (already on traceless `C`), and with `2`
fixed no trace coefficient below `½ − 1/m − 1/n` works. -/
theorem corollary_6_3 {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] :
    (∀ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 →
      frobSq (tracelessPart (tr1 C)) + frobSq (tracelessPart (tr2 C)) ≤
        2 * frobSq C + (1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ)) *
          ‖C.trace‖ ^ 2) ∧
    (2 ≤ Fintype.card U → 2 ≤ Fintype.card V →
      (∀ a b : ℝ, a < 2 → ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧ C.trace = 0 ∧
        a * frobSq C + b * ‖C.trace‖ ^ 2 <
          frobSq (tracelessPart (tr1 C)) + frobSq (tracelessPart (tr2 C))) ∧
      (∀ b : ℝ, b < 1 / 2 - 1 / (Fintype.card U : ℝ) - 1 / (Fintype.card V : ℝ) →
        ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧
          2 * frobSq C + b * ‖C.trace‖ ^ 2 <
            frobSq (tracelessPart (tr1 C)) + frobSq (tracelessPart (tr2 C)))) := by sorry

end WernerNondistill
