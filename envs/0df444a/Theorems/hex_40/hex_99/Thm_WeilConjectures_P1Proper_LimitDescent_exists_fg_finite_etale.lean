-- Prove2me | Theorems.hex_40.hex_99.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_finite_etale
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_finite_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:44.074138+00:00
-- url     : https://prove2.me/theorems/40999bc9-f053-5273-bf38-108e328bb89d
-- title:
--   Finite étale algebras descend to a finitely generated subalgebra
-- statement:
--   Let $R_0$ be noetherian, $R$ finite type over $R_0$, $S$ finite type over $R$ and $B$ an $R_0$-algebra. If $(R\otimes_{R_0}B)\otimes_RS$ is finite and étale over $R\otimes_{R_0}B$, then it is so over $R\otimes_{R_0}T'$ for all $T'$ containing some finitely generated $T\subseteq B$.
-- source:
--   EGA IV₄, 17.7.8 (ii); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_finite_etale [IsNoetherianRing R₀] [Algebra.FiniteType R₀ R]
    [Algebra.FiniteType R S] (hfin : Module.Finite (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S))
    (het : Algebra.Etale (R ⊗[R₀] B) ((R ⊗[R₀] B) ⊗[R] S)) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      Module.Finite (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) ∧
        Algebra.Etale (R ⊗[R₀] T') ((R ⊗[R₀] T') ⊗[R] S) := by sorry
