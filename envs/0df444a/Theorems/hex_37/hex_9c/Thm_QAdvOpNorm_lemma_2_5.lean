-- Prove2me | Theorems.hex_37.hex_9c.Thm_QAdvOpNorm_lemma_2_5
-- name    : QAdvOpNorm.lemma_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:27.931265+00:00
-- url     : https://prove2.me/theorems/379c0c65-5e29-539b-acc4-d66054f57b19
-- title:
--   Lemma 2.5: uniform one-point reprogramming changes the acceptance probability by at most 4T²/N
-- statement:
--   Fix an arbitrary oracle $H:[N]\to\mathbb Z_M$, $h\in\mathbb Z_M$, and a quantum circuit making at most $T$ (standard) oracle queries whose initial state, inter-query operations and final measurement are independent of $x\leftarrow[N]$. Write $a(x)$ for its acceptance probability with oracle $H_{x\to h}$ and $a(\emptyset)$ with oracle $H$. Then $|\mathbb E_{x\leftarrow[N]}[a(x)]-a(\emptyset)|\le4T^2/N$.
--
--   Differences from the source:
--   - encoding: a circuit making at most T oracle queries, with a final measurement → for every t ≤ T, a StdCirc with exactly t standard queries |x⟩|u⟩|w⟩ ↦ |x⟩|u + G(x)⟩|w⟩, a unit initial state, unitaries U_0..U_t and an accepting orthogonal projector; reason: measurements purified and deferred (as in the proof, p. 31); quantifying over every t ≤ T is "at most T"
--   - encoding: H : [N] → Z_M (N, M implicit) → parameters N, M (K) are naturals with 0 < N, 0 < M (0 < K); reason: the paper's N, M, K ≥ 1 (p. 25: "For all K, N, M ≥ 1")
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Lemma 2.5, p. 13

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Lemma 2.5 (Uniform one-point reprogramming; arXiv:2609.37467v1, p. 13). Fix an arbitrary
oracle `H : [N] → Z_M`, `h ∈ Z_M`, and a quantum circuit making at most `T` oracle queries
(here `t ≤ T` standard queries) whose initial state, inter-query operations and final measurement
are independent of `x ← [N]`. With `a(x)` its acceptance probability with oracle `H_{x→h}` and
`a(∅)` with oracle `H`: `|E_{x←[N]}[a(x)] − a(∅)| ≤ 4T²/N`. -/
theorem lemma_2_5 (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (H : Fin N → Fin M) (h : Fin M)
    (T t : ℕ) (ht : t ≤ T) (W : Type) [Fintype W] [DecidableEq W] (c : StdCirc N M W t)
    (hc : c.WF) :
    |(1 / (N : ℝ)) * ∑ x : Fin N, c.accProb (reprogram H x h) - c.accProb H| ≤
      4 * (T : ℝ) ^ 2 / N := by sorry

end QAdvOpNorm
