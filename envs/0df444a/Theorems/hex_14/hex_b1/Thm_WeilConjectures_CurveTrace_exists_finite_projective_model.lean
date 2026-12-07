-- Prove2me | Theorems.hex_14.hex_b1.Thm_WeilConjectures_CurveTrace_exists_finite_projective_model
-- name    : WeilConjectures.CurveTrace.exists_finite_projective_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:59.431851+00:00
-- url     : https://prove2.me/theorems/14b13316-4877-514f-a115-48e6fc82690c
-- title:
--   Bounded injective complexes with finite cohomology over $\mathbb Z/n[G]$ are perfect
-- statement:
--   Let $G$ be a finite group, $n\ne0$, and $K_0$ a complex of injective $\mathbb Z/n[G]$-modules (universe $1$), zero outside degrees $0,1,2$, with finite cohomology. There is a complex $P$ of finite projective $\mathbb Z/n[G]$-modules, zero outside degrees $0,1,2$, homotopy equivalent to $K_0$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 03TO): over a left Noetherian ring, perfect means finite Tor-dimension with finite cohomology, p. 11. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {A : Type} [Ring A]
  {K L : CochainComplex (ModuleCat.{1} A) ℤ} (e : HomotopyEquiv L K)
  (he : e.hom ≫ e.inv = 𝟙 L)
variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K₀ : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)

theorem WeilConjectures.CurveTrace.exists_finite_projective_model
    (hinj : ∀ i, Injective (K₀.X i))
    (hzero : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (K₀.X i))
    (hfinite : ∀ i : ℤ, Finite (K₀.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (_ : HomotopyEquiv P K₀),
        (∀ i, Finite (P.X i)) ∧
          (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
            (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by sorry
