-- Prove2me | Theorems.hex_17.hex_d0.Thm_WeilConjectures_Etale_exists_isLocalization_away_of_isDVR
-- name    : WeilConjectures.Etale.exists_isLocalization_away_of_isDVR
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:15.610749+00:00
-- url     : https://prove2.me/theorems/17d0c09e-956f-59e8-b0aa-92133a49b5d7
-- title:
--   Inverting the uniformizer of $A_{\mathfrak p}$ inverts all nonzero elements of $A$
-- statement:
--   Let $A$ be a domain, $\mathfrak p$ a prime with $A_{\mathfrak p}$ a discrete valuation ring with uniformizer $\pi$, $H$ a domain and a faithful $A$-algebra, $R$ the localization of $H$ at $A\setminus\mathfrak p$ and $B_F$ the localization of $H$ at $A\setminus0$. Then $B_F$ is an $R$-algebra (compatibly with $H$) and is the localization of $R$ at $\pi$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped nonZeroDivisors

theorem WeilConjectures.Etale.exists_isLocalization_away_of_isDVR (A : Type) [CommRing A] [IsDomain A] (p : Ideal A)
    [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)] (π : A)
    (hπ : Irreducible (algebraMap A (Localization.AtPrime p) π))
    (H : Type) [CommRing H] [IsDomain H] [Algebra A H] [FaithfulSMul A H]
    (R BF : Type) [CommRing R] [Algebra H R] [IsLocalization (p.primeCompl.map (algebraMap A H)) R]
    [CommRing BF] [Algebra H BF] [IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF] :
    ∃ (_ : Algebra R BF) (_ : IsScalarTower H R BF),
      IsLocalization.Away (algebraMap H R (algebraMap A H π)) BF := by sorry
