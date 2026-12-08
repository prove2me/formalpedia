-- Prove2me | Theorems.hex_3a.hex_2c.Thm_collatz_all_29_deep_ternary_cylinders_have_smaller_target_6014
-- name    : collatz_all_29_deep_ternary_cylinders_have_smaller_target_6014
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:06:33.296817+00:00
-- url     : https://prove2.me/theorems/3a2cab40-0c85-5e14-a440-3f959fdafe48
-- title:
--   A smaller 6014-class predecessor in one deep ternary progression per target class
-- statement:
--   One deep ternary progression inside each of the 29 sufficient classes admits a strictly smaller positive ordinary Collatz predecessor in residue 6014 modulo 6561. The 29 progressions are displayed explicitly.
-- source:
--   Extends the fixed negative-trajectory method of collatz_mod6561_deep_1640_reaches_from_smaller_6014 to every target class.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_all_29_deep_ternary_cylinders_have_smaller_target_6014 (n : ℕ)
    (h : ∃ depth residue : ℕ, (depth,residue) ∈ ([
      (32, 1672061186034281), (36, 58704005309031398), (36, 97107124886974532),
      (32, 651452410143227), (34, 5700208588753223), (36, 23818728745861679),
      (34, 10748964767363219), (31, 463255047212960), (34, 9185478983019479),
      (34, 1188900648511391), (34, 3354979912237613), (34, 8403736090847609),
      (34, 11286413005731383), (36, 49689532583674517), (32, 1824066748401032),
      (36, 126495771739560785), (34, 14804256020504798), (36, 53207375598447932),
      (36, 57531390970773593), (36, 95934510548716727), (36, 22646114407603874),
      (36, 61049233985547008), (34, 12459027343989188), (36, 99452353563490142),
      (36, 50862146921932322), (32, 1349954161019021), (36, 127668386077818590),
      (34, 2182365573979808), (36, 47857322680146695)
    ] : List (ℕ×ℕ)) ∧ n % 3^depth = residue) :
    ∃ k t : ℕ, 0<k ∧ k<n ∧ k%6561=6014 ∧ collatzStep^[t] k=n := by sorry
