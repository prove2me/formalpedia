-- Prove2me | Theorems.hex_35.hex_ec.Thm_Sublemma_MO_mo_22420
-- name    : Sublemma.MO.mo_22420
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:53.531499+00:00
-- url     : https://prove2.me/theorems/35ec7f84-0707-531a-9a1d-be1665be36af
-- title:
--   Catalan Hankel determinants as determinants of the matrices `H_n^{(p)}(0, 0)`
-- statement:
--   # Catalan Hankel determinants as determinants of the matrices `H_n^{(p)}(0, 0)`
--
--   The question defines matrices `H_n^{(p)}(k, c) = (h)_{i,j=0}^{n-1}`: `H_n^{(0)}(k, c)` has entry
--   `1` at `(i, j)` if `i + j = k + 2l` for some `l ≥ 0` and `|j - i| ≤ k`, and `0` otherwise, and for
--   `p > 0`: `H^{(p)}(0, c) = c H^{(p-1)}(0, c) + H^{(p-1)}(1, c)`,
--   `H^{(p)}(k, c) = H^{(p-1)}(k-1, c) + c H^{(p-1)}(k, c) + H^{(p-1)}(k+1, c)` for `k ≥ 1`.
--   It states the connection with Hankel determinants: for the sequence
--   `a = (1, 0, 1, 0, 2, 0, 5, 0, 14, 0, ...)` (Catalan numbers interleaved with zeros),
--   `det (a(i + j + p))_{i,j=0}^{n-1} = det H_n^{(p)}(0, 0)`.
--
--   This file formalizes that identity for the finite range `1 ≤ n ≤ 4` and `0 ≤ p ≤ 3`. The
--   question's actual ask (a direct closed formula for the determinants of `H_n^{(p)}(k, c)` in the
--   literature) and the identity for all `n, p` are not formalized.
--
--   Source: https://mathoverflow.net/questions/22420
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/22420

import Mathlib
import Definitions.hex_82.hex_f5.Def_Sublemma_Rem_mo_22420

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_22420 : ∀ n ∈ Finset.Icc 1 4, ∀ p ∈ Finset.range 4,
    (Matrix.of fun (i j : Fin n) => a ((i : ℕ) + j + p)).det = (H n 0 p 0).det := by sorry
end Sublemma.MO
