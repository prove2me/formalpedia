-- Prove2me | Theorems.hex_29.hex_f0.Thm_WeilConjectures_Etale_exists_unit_mul_pow_ramificationIdx
-- name    : WeilConjectures.Etale.exists_unit_mul_pow_ramificationIdx
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:28.328751+00:00
-- url     : https://prove2.me/theorems/29f0bfc3-e738-51de-8dde-4b471ea5ca70
-- title:
--   $\pi=u\varpi^e$ at a prime with ramification index $e$
-- statement:
--   Let $R\to S$, $\mathfrak q$ a prime of $S$ whose localization is a discrete valuation ring with uniformizer $\varpi$, and $\pi\in R$ with $\mathfrak q\cap R=(\pi)$ and image nonzero. Then $\pi=u\varpi^{e}$ in $S_{\mathfrak q}$ for a unit $u$, where $e$ is the ramification index of $\mathfrak q$ over $R$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Remark 116.1 (tag 09EM) and Lemma 116.4 (tag 0BRM), p. 342–344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing

theorem WeilConjectures.Etale.exists_unit_mul_pow_ramificationIdx {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    [IsDiscreteValuationRing (Localization.AtPrime q)]
    (π : R) (hπ : q.under R = Ideal.span {π})
    (ϖ : Localization.AtPrime q) (hϖ : Irreducible ϖ)
    (hπ0 : algebraMap R (Localization.AtPrime q) π ≠ 0) :
    ∃ u : (Localization.AtPrime q)ˣ,
      algebraMap R (Localization.AtPrime q) π = u * ϖ ^ (q.ramificationIdx R) := by sorry
