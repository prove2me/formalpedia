-- Prove2me | Theorems.hex_31.hex_97.Thm_WeilConjectures_Etale_TraceFlat_finrank_atPrime_fibre_comp
-- name    : WeilConjectures.Etale.TraceFlat.finrank_atPrime_fibre_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:05:01.853593+00:00
-- url     : https://prove2.me/theorems/3197c04a-9661-59e3-a37a-fc43150ea101
-- title:
--   Lengths of local factors of a fibre over a field
-- statement:
--   Let $K$ be a field, $R\to S$ flat with $S$ finite over $K$, $p$ a prime of $R$ and $q$ a prime of the fibre $S\otimes_R\kappa(p)$. The $K$-dimension of the localization of $S$ at the prime under $q$ equals that of the corresponding localization computed through the fibre.
-- source:
--   Auxiliary lemma of this formalization (trace formula, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct

theorem WeilConjectures.Etale.TraceFlat.finrank_atPrime_fibre_comp {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Module.Finite K S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal (p.Fiber S)) [q.IsPrime] :
    Module.finrank K (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight)) =
      Module.finrank K (Localization.AtPrime p) *
        Module.finrank p.ResidueField (Localization.AtPrime q) := by sorry
