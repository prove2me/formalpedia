-- Prove2me | Theorems.hex_20.hex_ac.Thm_collatz_residual_twentyseven_mod_thirtytwo_after_two_inverse_runs
-- name    : collatz_residual_twentyseven_mod_thirtytwo_after_two_inverse_runs
-- status  : Open
-- author  : @joaobasso
-- created : 2026-11-30T20:54:58.287042+00:00
-- url     : https://prove2.me/theorems/20acab9f-1642-5317-8d00-78b3b68e3049
-- title:
--   Residual mergers for 27 modulo 32 after two inverse runs along the ordinary orbit
-- statement:
--   Let $C$ be the ordinary Collatz map. Suppose $n\ge 2{,}310{,}000$ satisfies $n\equiv27\pmod{32}$, its residue modulo $9$ belongs to $\{0,1,3,6,7\}$, and its residues modulo $81$ and $9216$ differ from $10$ and $1563$, respectively. Assume every start that reaches one of $n,C(n),\ldots,C^{128}(n)$ in at most 16 steps is at least $n$. Assume also that whenever $3\cdot 2^{a+m}\le3^m$, one has $3^m\nmid 2^a(3n+1)+1$.
--
--   For nonnegative integers $t,e,h,d$, write $y=C^t(n)$ and $z=2^e y+1$. Whenever $3^h\mid z$, define
--   $$x=2^h(z/3^h)-1,\qquad w=2^d x+1,\qquad r=v_3(w).$$
--   Suppose every such choice gives $2^r(w/3^r)-1\ge n$. Prove that there nevertheless exist a positive integer $k<n$ and nonnegative integers $a,b$ for which $C^a(n)=C^b(k)$.
-- source:
--   Residual case of https://prove2.me/theorems/06067a9c-68bd-455a-bf8a-a7075404caff after applying the proved two-run criterion https://prove2.me/theorems/23861851-bf9c-46bb-b5ca-3a429c228915 to this branch.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic

theorem collatz_residual_twentyseven_mod_thirtytwo_after_two_inverse_runs (n : ℕ)
    (hlarge : 2310000 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1)
    (hmiss : ¬ (∃ t e h d : ℕ,
      let y := collatzStep^[t] n
      let z := 2^e*y+1
      let x := 2^h*(z/3^h)-1
      let w := 2^d*x+1
      let r := w.factorization 3
      3^h ∣ z ∧ 2^r*(w/3^r)-1<n)) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  sorry
