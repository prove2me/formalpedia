-- Prove2me | Theorems.hex_0c.hex_d0.Thm_Sierpinski1960_key_lemma
-- name    : Sierpinski1960.key_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:13:34.418413+00:00
-- url     : https://prove2.me/theorems/0cd07f8a-6787-504d-809e-567027ddbc07
-- title:
--   Sierpiński's covering lemma for $k\cdot 2^n+1$
-- statement:
--   Let $p = F_5/641 = 6700417$, where $F_5 = 2^{32}+1$. Let $k$ be a natural number with $k>p$ satisfying the two congruences
--   $$k \equiv 1 \pmod{(2^{32}-1)\cdot 641}, \qquad k \equiv -1 \pmod{p}.$$
--   Then for every integer $n \ge 1$ the number $k\cdot 2^n+1$ is composite, i.e.
--   $$k\cdot 2^n + 1 > 1 \quad\text{and}\quad k\cdot 2^n+1 \text{ is not prime}.$$
--
--   This is the central claim of Sierpiński's proof: every $n\ge1$ is covered by one of the primes $F_0,\dots,F_4$, $641$, $p$, each of which divides $k\cdot 2^n+1$ for the $n$ in its residue class.
--
--   **Formalization Note** The first congruence is `Nat.ModEq`; the second is `Int.ModEq` applied to the integer cast of $k$, so that $-1$ is literal. $p$ is written `fermatNumber 5 / 641`.
-- source:
--   W. Sierpinski, Sur un probleme concernant les nombres k*2^n+1, Elemente der Mathematik 15 (1960), 73-74, https://eudml.org/doc/140712 ; scan https://gdz.sub.uni-goettingen.de/id/PPN378850199_0015 p. 73, congruences (1) and the claim following them.

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

open Nat

namespace Sierpinski1960
theorem key_lemma (k : ℕ) (hkp : fermatNumber 5 / 641 < k)
    (h₁ : k ≡ 1 [MOD (2 ^ 32 - 1) * 641])
    (h₂ : (k : ℤ) ≡ -1 [ZMOD ((fermatNumber 5 / 641 : ℕ) : ℤ)]) :
    ∀ n : ℕ, 1 ≤ n → 1 < k * 2 ^ n + 1 ∧ ¬ (k * 2 ^ n + 1).Prime := by sorry
end Sierpinski1960
