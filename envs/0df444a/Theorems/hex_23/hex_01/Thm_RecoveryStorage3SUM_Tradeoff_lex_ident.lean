-- Prove2me | Theorems.hex_23.hex_01.Thm_RecoveryStorage3SUM_Tradeoff_lex_ident
-- name    : RecoveryStorage3SUM.Tradeoff.lex_ident
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:50:31.476279+00:00
-- url     : https://prove2.me/theorems/23010300-fca0-5b16-a218-df8d09400425
-- title:
--   Section 4.1: lexicographic identification $[mk]\cong[m]\times[k]$
-- statement:
--   Lexicographic identification of pairs with domain points, Section 4.1, p.10.
--
--   Let $m,k\in\mathbb N$ with $k\ge1$. The map
--
--   $$\phi:[mk]\to[m]\times[k],\qquad \phi(x)=\bigl(\lfloor x/k\rfloor,\ x\bmod k\bigr)$$
--
--   is a bijection, where $[N]=\{0,1,\dots,N-1\}$.
--
--   To apply Lemma 2.3 (Fiat–Naor), the paper identifies the $n^2/L\le p$ pairs of $A^{(k)}_i\times B$ with the first $n^2/L$ points of $[2p]$ via the lexicographic order. With $A^{(k)}_i$ and $B$ enumerated as $[m]$ and $[k]$, this identification is $\phi^{-1}$. The bijection ensures that the padded self-map $G^{(k)}_i$ sees each pair exactly once, so the preimage of a residue $r$ is exactly $M_r\cap(A^{(k)}_i\times B)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, definition of the padded self-map G_i^(k) (pairs identified with the first n^2/L points of [2p] via the lexicographic order), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1, p.10: the pairs of `A_i^(k) × B` (indexed as `[m] × [k]`) are identified with the
first `m * k` points of the domain via the lexicographic order, `x ↦ (x / k, x mod k)`; this map is
a bijection from `[m k]` onto `[m] × [k]`. -/
theorem lex_ident (m k : ℕ) (hk : 0 < k) :
    Set.BijOn (fun x : ℕ => (x / k, x % k)) (↑(Finset.range (m * k)) : Set ℕ)
      (↑(Finset.range m ×ˢ Finset.range k) : Set (ℕ × ℕ)) := by sorry

end RecoveryStorage3SUM.Tradeoff
