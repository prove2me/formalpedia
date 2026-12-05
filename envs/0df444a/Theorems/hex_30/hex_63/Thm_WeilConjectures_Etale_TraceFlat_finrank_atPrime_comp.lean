-- Prove2me | Theorems.hex_30.hex_63.Thm_WeilConjectures_Etale_TraceFlat_finrank_atPrime_comp
-- name    : WeilConjectures.Etale.TraceFlat.finrank_atPrime_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:26.77275+00:00
-- url     : https://prove2.me/theorems/306351f2-b257-5e4e-b5c5-9086ada4f8fe
-- title:
--   Ranks of localizations of a flat finite algebra over a field multiply along a prime
-- statement:
--   Let $K\to R\to S$ with $S$ finite over the field $K$ and flat over $R$, $p$ a prime of $R$ and $q$ a prime of $S$ over $p$. Then $\dim_KS_q=\dim_KR_p\cdot\dim_{\kappa(p)}(\kappa(p)\otimes_{R_p}S_q)$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct

theorem WeilConjectures.Etale.TraceFlat.finrank_atPrime_comp {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Module.Finite K S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    letI := Localization.AtPrime.algebraOfLiesOver p q
    Module.finrank K (Localization.AtPrime q) =
      Module.finrank K (Localization.AtPrime p) *
        Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
          (IsLocalRing.ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p]
            Localization.AtPrime q) := by sorry
