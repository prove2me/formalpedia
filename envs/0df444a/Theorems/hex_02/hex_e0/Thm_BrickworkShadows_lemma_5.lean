-- Prove2me | Theorems.hex_02.hex_e0.Thm_BrickworkShadows_lemma_5
-- name    : BrickworkShadows.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:27.70791+00:00
-- url     : https://prove2.me/theorems/02e0da2d-74dc-5b28-b194-24a775184e49
-- title:
--   Lemma 5 — $t_{ob}=4t_1+2t_2$ and the recursions (35) for the traces (33)-(34)
-- statement:
--   For $n=2M$ and the traces $t_1,t_2$ of Eqs. (33)-(34): $t_{ob}(n)=4t_1(n)+2t_2(n)$; for every even $n\ge4$, $t_1(n)=24t_2(n-2)$ and $t_2(n)=24t_1(n-2)+60t_2(n-2)$ (Eq. (35)); and $t_1(4)=48$, $t_2(4)=216$ (Eq. (36)).
--
--   Differences from the source:
--   - reading: (33)-(34) print the factors without positions; the recursion at n = 4 uses t(2) → A on qubit 1 and (1 + F_(2)) on (2j+1, 2j+2), (4F_(2) − 1) on (2j−1, 2j), 1₄ on qubit n − 1, on n − 1 qubits; t(2) given by (33)-(34) with no brick factors (t₁(2) = Tr 1₄ = 4, t₂(2) = Tr F = 2); reason: this is the layout produced by tracing out qubit 1 of the first brick in Eq. (37), Tr₁(1 + F_(2)) = 4·1 + 2F; with it (35), (36) and t_ob = 4t₁ + 2t₂ hold (checked numerically for n = 2, 4, 6)
--   - encoding: n even, t_k(n) → M = n/2 with [NeZero M], lem5t1 M = t₁(2M), lem5t2 M = t₂(2M); recursion as n = 2(M+1); reason: Lean convention; same values
-- source:
--   arXiv:2211.09835v2, Lemma 5, p. 9

import Mathlib
import Definitions.hex_30.hex_5b.Def_BrickworkShadows_TwoCopyTraces

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Lemma 5, p. 9: for `n = 2M` qubits, `t_ob(n) = 4t₁(n) + 2t₂(n)` for the traces
(33)-(34); the recursions (35) `t₁(n) = 24 t₂(n−2)`, `t₂(n) = 24 t₁(n−2) + 60 t₂(n−2)` hold for
every even `n ≥ 4` (here `n = 2(M+1)`, `M ≥ 1`; `t₁(2) = Tr 1₄`, `t₂(2) = Tr F` are given by
(33)-(34) with no brick factors); and the base values (36) are `t₁(4) = 48`, `t₂(4) = 216`. -/
theorem lemma_5 :
    (∀ (M : ℕ) [NeZero M], tOB M = 4 * lem5t1 M + 2 * lem5t2 M) ∧
    (∀ (M : ℕ) [NeZero M],
      lem5t1 (M + 1) = 24 * lem5t2 M ∧
      lem5t2 (M + 1) = 24 * lem5t1 M + 60 * lem5t2 M) ∧
    lem5t1 2 = 48 ∧ lem5t2 2 = 216 := by sorry

end BrickworkShadows
