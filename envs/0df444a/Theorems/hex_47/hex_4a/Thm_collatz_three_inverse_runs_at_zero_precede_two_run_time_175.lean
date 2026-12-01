-- Prove2me | Theorems.hex_47.hex_4a.Thm_collatz_three_inverse_runs_at_zero_precede_two_run_time_175
-- name    : collatz_three_inverse_runs_at_zero_precede_two_run_time_175
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-11-30T21:36:39.747209+00:00
-- url     : https://prove2.me/theorems/474a2164-bd2e-5455-a8de-0cce935fc052
-- title:
--   A three-run Collatz merger at the initial point with first two-run certificate at time 175
-- statement:
--   For every $j\ge0$, the ordinary Collatz map $C$ takes $16{,}777{,}216j+1{,}798{,}591$ to the larger start $17{,}006{,}112j+1{,}823{,}131$ in 31 steps. Every larger target is $27$ modulo $32$. The inverse construction at the initial point uses three runs with $(e,h)=(3,3),(3,3),(1,6)$, where a run replaces $y$ by $2^h(2^ey+1)/3^h-1$ whenever $3^h$ divides $2^ey+1$.
--
--   At $j=748$, put $n=12{,}722{,}394{,}907$. Say that there is a two-run certificate at time $t$ when some first inverse run from $C^t(n)$, followed by a second with the full available power of 3, gives a smaller positive start. The least $t$ admitting such a certificate is exactly $175$. In addition, no start below $n$ reaches any of the first 129 orbit points in at most 16 steps. Every pair with $3\cdot2^{a+m}\le3^m$ also satisfies $3^m\nmid 2^a(3n+1)+1$.
-- source:
--   Original explicit affine family and finite certificate for the earlier filters in https://prove2.me/theorems/20acab9f-1642-5317-8d00-78b3b68e3049. The two-run predicate is from https://prove2.me/theorems/23861851-bf9c-46bb-b5ca-3a429c228915.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic

theorem collatz_three_inverse_runs_at_zero_precede_two_run_time_175 :
    (∀ j : ℕ, collatzStep^[31] (16777216*j+1798591) = 17006112*j+1823131) ∧
    (let n : ℕ := 12722394907
     let twoAt : ℕ → Prop := fun t => ∃ e h d : ℕ,
       let y := collatzStep^[t] n
       let z := 2^e*y+1
       let x := 2^h*(z/3^h)-1
       let w := 2^d*x+1
       let r := w.factorization 3
       3^h ∣ z ∧ 2^r*(w/3^r)-1<n
     (∀ t : ℕ, t≤128 → n≤collatzMinPreimage 16 (collatzStep^[t] n)) ∧
     (∀ a m : ℕ, 3*2^(a+m)≤3^m → ¬3^m ∣ 2^a*(3*n+1)+1) ∧
     (∀ t : ℕ, t<175 → ¬twoAt t) ∧ twoAt 175) := by sorry
