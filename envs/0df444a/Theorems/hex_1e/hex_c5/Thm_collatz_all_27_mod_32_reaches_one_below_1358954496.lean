-- Prove2me | Theorems.hex_1e.hex_c5.Thm_collatz_all_27_mod_32_reaches_one_below_1358954496
-- name    : collatz_all_27_mod_32_reaches_one_below_1358954496
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-11-30T21:34:33.773596+00:00
-- url     : https://prove2.me/theorems/1ec5c0bd-96d1-5f51-92ab-efc53ccfe223
-- title:
--   Every start congruent to 27 modulo 32 below 1,358,954,496 reaches one
-- statement:
--   For the ordinary Collatz map $C$, every natural number $n\equiv27\pmod{32}$ with $n<1{,}358{,}954{,}496$ satisfies $C^i(n)=1$ for some nonnegative integer $i$. This covers exactly $42{,}467{,}328$ starting values.
-- source:
--   Combines the coprime-to-six convergence theorem https://prove2.me/theorems/2735d89f-2986-4d18-a508-95239f0c8d05 and the ordinary/Syracuse embedding https://prove2.me/theorems/9ee87804-6ee2-4f12-8594-d5f791166dc2 with the two finite 27 modulo 32 basin-entry certificates proved for this branch.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_all_27_mod_32_reaches_one_below_1358954496 (n : ℕ) (hclass : n % 32 = 27) (hsmall : n < 1358954496) :
    ∃ i : ℕ, collatzStep^[i] n = 1 := by sorry
