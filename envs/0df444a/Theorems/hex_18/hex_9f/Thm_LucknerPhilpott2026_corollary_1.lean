-- Prove2me | Theorems.hex_18.hex_9f.Thm_LucknerPhilpott2026_corollary_1
-- name    : LucknerPhilpott2026.corollary_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:03:36.513184+00:00
-- url     : https://prove2.me/theorems/189f83ec-3d14-5176-8a59-6bb859403029
-- title:
--   Luckner and Philpott Corollary 1: infinitely many prime Sierpiński numbers in a progression
-- statement:
--   There are infinitely many primes $p=36893488147419103230\,m+10691053702625738573$ ($m\ge0$) that are Sierpiński numbers, i.e. odd with $p\cdot2^n+1$ composite for every $n\ge0$.
--
--   This is Corollary 1 of Luckner and Philpott (2026).
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 6, Corollary 1.

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem corollary_1 :
    {p : ℕ | p.Prime ∧ (∃ m : ℕ, p = 36893488147419103230 * m + 10691053702625738573) ∧ IsSierpinski p}.Infinite := by sorry
end LucknerPhilpott2026
