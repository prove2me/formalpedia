-- Prove2me | Theorems.hex_17.hex_c2.Thm_WeilConjectures_Etale_exists_affine_chart_restriction
-- name    : WeilConjectures.Etale.exists_affine_chart_restriction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:35.683146+00:00
-- url     : https://prove2.me/theorems/17c20995-4b76-5a67-876c-a086f8ba49bb
-- title:
--   Restriction of a chart to an affine open neighbourhood is given by a good algebra map
-- statement:
--   Let $f:X\to\operatorname{Spec}K$ be locally of finite type, $d\in\mathbb N$ and $x\in X$. There is a finitely generated $K$-algebra $B$ and an open immersion $\iota:\operatorname{Spec}B\to X$ over $K$ whose image contains $x$, such that for every $K$-morphism $u:X\to\mathbb A^d_K$ which is flat, quasi-finite and of finite presentation, there is a $K$-algebra map $h:K[x_1,\dots,x_d]\to B$ with $u\circ\iota=\operatorname{Spec}h$ and $h$ satisfying `ChartGood` (its spectrum is flat, quasi-finite and of finite presentation).
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization (restriction of a chart to an affine open), used to make the cited reduction local on $X$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.exists_affine_chart_restriction {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (d : ℕ) (x : X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (ιB : Spec (.of B) ⟶ X) (_ : IsOpenImmersion ιB),
      x ∈ Set.range ιB ∧ Algebra.FiniteType K B ∧
      ιB ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      ∀ (u : X ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u]
        [LocallyQuasiFinite u],
        u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f →
        ∃ h : MvPolynomial (Fin d) K →ₐ[K] B,
          ιB ≫ u = Spec.map (CommRingCat.ofHom h.toRingHom) ∧ ChartGood h := by sorry
