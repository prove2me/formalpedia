-- Prove2me | Theorems.hex_04.hex_d0.Thm_CentralStrQ_lemma_9_5
-- name    : CentralStrQ.lemma_9_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:37.860436+00:00
-- url     : https://prove2.me/theorems/04d01f4a-da10-5741-b049-f49bc65a04b1
-- title:
--   Lemma 9.5 — a common preceding symbol extends the suffix-array predecessor
-- statement:
--   Let $T\in\Sigma^n$ be a string over a linearly ordered alphabet, and let $p,j\in[2\,.\,.\,n]$ be such that the suffix $T[p\,.\,.\,n]$ is the predecessor of the suffix $T[j\,.\,.\,n]$ in lexicographic order, i.e., $T[p\,.\,.\,n]\prec T[j\,.\,.\,n]$ and no suffix of $T$ lies strictly between them. If $T[p-1]=T[j-1]$, then $T[p-1\,.\,.\,n]$ is the predecessor of $T[j-1\,.\,.\,n]$ in lexicographic order, and
--   $$
--   \mathrm{PLCP}_T[j-1]=\mathrm{PLCP}_T[j]+1 .
--   $$
--
--   Prepending a common symbol to two lexicographically adjacent suffixes keeps them adjacent and lengthens their longest common prefix by one. This is the reducibility argument of Kärkkäinen, Manzini and Puglisi, used in the bound on PLCP breaks (Theorem 9.6) and at periodic positions (Proposition 9.16).
--
--   Differences from the source:
--   - encoding: "predecessor in lexicographic order" → $T[p\,.\,.\,n]\prec T[j\,.\,.\,n]$ and every suffix $\prec T[j\,.\,.\,n]$ is $\preceq T[p\,.\,.\,n]$; reason: literal definition
--   - encoding: strings in $\Sigma^n$ with 1-based positions → lists over a linearly ordered type, 1-based access; reason: a Lean convention; same instances
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 9.5, p.164 (PDF p.165)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings

set_option autoImplicit false

namespace CentralStrQ

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 9.5, p.164 (PDF p.165): "Let T ∈ Σⁿ, and let p, j ∈ [2..n] be such that the suffix starting at p is the predecessor of
the suffix starting at j in lexicographic order. If T[p − 1] = T[j − 1], then the suffix starting at
p − 1 is the predecessor of the suffix starting at j − 1, and PLCP_T[j − 1] = PLCP_T[j] + 1."

**Formalization Note.** Positions are 1-based (`T[x]` is list entry `x − 1`, written `T[x − 1]?`).
"The suffix starting at p is the predecessor of the suffix starting at j" means
`T[p..n] ≺ T[j..n]` and every suffix `T[q..n]`, `q ∈ [1..n]`, with `T[q..n] ≺ T[j..n]` satisfies
`T[q..n] ⪯ T[p..n]`. -/
theorem lemma_9_5 {α : Type} [LinearOrder α] (T : List α) (p j : ℕ)
    (hp : p ∈ Finset.Icc 2 T.length) (hj : j ∈ Finset.Icc 2 T.length)
    (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p)
    (hc : T[p - 2]? = T[j - 2]?) :
    (suffix T (p - 1) < suffix T (j - 1) ∧
      ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T (j - 1) →
        suffix T q ≤ suffix T (p - 1)) ∧
    PLCP T (j - 1) = PLCP T j + 1 := by sorry

end CentralStrQ
