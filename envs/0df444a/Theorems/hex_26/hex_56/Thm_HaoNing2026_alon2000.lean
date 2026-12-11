-- Prove2me | Theorems.hex_26.hex_56.Thm_HaoNing2026_alon2000
-- name    : HaoNing2026.alon2000
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:56:47.148711+00:00
-- url     : https://prove2.me/theorems/26562d8e-cb61-53bb-bd0b-b54eafc14545
-- title:
--   Alon (2000): the prime cyclic case
-- statement:
--   For a prime $p$, $k<p$, distinct $a_1,\dots,a_k\in\mathbb Z/p$ and arbitrary $b_1,\dots,b_k\in\mathbb Z/p$, some permutation makes the sums $a_i+b_{\sigma(i)}$ pairwise distinct.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Section 1, Alon's theorem [1]

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem alon2000 (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) (a : Fin k → ZMod p)
    (ha : Function.Injective a) (b : Fin k → ZMod p) : HasDistinctSums a b := by sorry

end HaoNing2026
