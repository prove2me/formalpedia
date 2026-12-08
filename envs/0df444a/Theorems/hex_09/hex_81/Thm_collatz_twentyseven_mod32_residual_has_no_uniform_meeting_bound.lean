-- Prove2me | Theorems.hex_09.hex_81.Thm_collatz_twentyseven_mod32_residual_has_no_uniform_meeting_bound
-- name    : collatz_twentyseven_mod32_residual_has_no_uniform_meeting_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:15:36.079547+00:00
-- url     : https://prove2.me/theorems/0981730c-f9ed-5fdd-92dd-1c33acfcccbb
-- title:
--   No uniform pair of meeting times for the early 27 modulo 32 coalescence residual
-- statement:
--   Fix bounds $I,T$ for two ordinary Collatz iteration counts and any lower cutoff $N$. There exists an input $n\ge N$ in the early $27\bmod32$ residual, including its residue exclusions and the depth-16 inverse search along the first 128 steps, such that no smaller start meets its orbit with times bounded by $I$ and $T$.
--
--   The result concerns a fixed pair of finite search bounds. A meeting at a later time is compatible with the conclusion.
-- source:
--   Analogue for the early 27 modulo 32 coalescence residual https://prove2.me/theorems/2f2c89a6-40b8-4b55-81e9-679859a06e43, adapting the verified reverse-shadow argument for 15 modulo 16 at https://prove2.me/theorems/da1b841f-250c-5fc0-8cb9-740011289643.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate

theorem collatz_twentyseven_mod32_residual_has_no_uniform_meeting_bound (I T N : ℕ) :
    ∃ n : ℕ, N≤n ∧ 2310000≤n ∧ n%32=27 ∧
      (n%9=0 ∨ n%9=1 ∨ n%9=3 ∨ n%9=6 ∨ n%9=7) ∧
      (∀ t : ℕ, t≤128 → n≤collatzMinPreimage 16 (collatzStep^[t] n)) ∧
      n%81≠10 ∧ n%9216≠1563 ∧
      ∀ k a b : ℕ, k<n → a≤I → b≤T → collatzStep^[a] n≠collatzStep^[b] k := by sorry
