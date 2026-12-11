-- Prove2me | Theorems.hex_40.hex_94.Thm_HaoNing2026_fsx_cor17
-- name    : HaoNing2026.fsx_cor17
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:56:22.699347+00:00
-- url     : https://prove2.me/theorems/4094d43c-d51d-5f23-bf6f-4ff6dfed2b86
-- title:
--   Feng-Sun-Xiang, Corollary 1.7: the conjecture for abelian $p$-groups
-- statement:
--   If $|Z|=q^n$ for a prime $q$, $k<q$, $a_1,\dots,a_k$ are distinct and $b_1,\dots,b_k$ arbitrary, then some permutation makes the sums $a_i+b_{\sigma(i)}$ pairwise distinct.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Section 1 and Claim 4, citing [4, Corollary 1.7]

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem fsx_cor17 {Z : Type*} [AddCommGroup Z] [Fintype Z] (q n : ℕ) (hq : q.Prime)
    (hcard : Fintype.card Z = q ^ n) (k : ℕ) (hk : k < q) (a : Fin k → Z)
    (ha : Function.Injective a) (b : Fin k → Z) : HasDistinctSums a b := by sorry

end HaoNing2026
