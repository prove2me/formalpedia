-- Prove2me | Theorems.hex_37.hex_55.Thm_HaoNing2026_sharpness
-- name    : HaoNing2026.sharpness
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T07:39:16.84101+00:00
-- url     : https://prove2.me/theorems/3755f61b-07db-5dcf-b117-44f898f99bd3
-- title:
--   The restriction $k<p(Z)$ is best possible
-- statement:
--   In every finite abelian group $Z$ with $|Z|>1$ there are $k=p(Z)$ distinct elements $a_1,\dots,a_k$ and elements $b_1,\dots,b_k$ such that no permutation $\sigma$ makes the sums $a_i+b_{\sigma(i)}$ pairwise distinct.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Section 1, the paragraph after Theorem 1.2

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem sharpness (Z : Type*) [AddCommGroup Z] [Fintype Z] [Nontrivial Z] :
    ∃ a b : Fin (leastPrimeDivisor Z) → Z, Function.Injective a ∧ ¬ HasDistinctSums a b := by sorry

end HaoNing2026
