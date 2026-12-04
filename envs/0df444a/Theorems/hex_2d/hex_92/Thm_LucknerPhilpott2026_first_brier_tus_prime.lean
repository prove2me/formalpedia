-- Prove2me | Theorems.hex_2d.hex_92.Thm_LucknerPhilpott2026_first_brier_tus_prime
-- name    : LucknerPhilpott2026.first_brier_tus_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:04:03.007425+00:00
-- url     : https://prove2.me/theorems/2d9277be-6a5f-5c1a-8e43-5485504faa3e
-- title:
--   The prime 11A + B of Theorem 2
-- statement:
--   Let $A$ and $B$ be the numbers of Theorem 2. The $140$-digit number $11A+B$ is prime, $[0,\infty)$-translated unit sensitive, and a Brier number.
--
--   Here a positive integer $n$ is **$[0,\infty)$-translated unit sensitive** if for every $d\ge0$ and every digit $c\in\{0,\dots,9\}$ the number $n\cdot10^d-(n\cdot10^d\bmod 10)+c$ (append $d$ zeros, then set the unit digit to $c$) is composite unless it equals $n$.
--
--   An odd $k$ is a **Brier number** if $k\cdot2^n+1$ and $k\cdot2^n-1$ are composite for every $n\ge0$.
--
--   The paper calls $11A+B$ the first known prime with both properties; only the mathematical properties are formalized here.
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 6, remark after Theorem 2 ('The first known prime that is both ... is A(11)+B').

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem first_brier_tus_prime :
    Nat.Prime (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783) ∧
      (∀ d : ℕ, IsTranslatedUnitSensitive d (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783)) ∧
      IsBrier (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783) := by sorry
end LucknerPhilpott2026
