-- Prove2me | Theorems.hex_41.hex_c6.Thm_WeilConjectures_Etale_chart_chain_lemma
-- name    : WeilConjectures.Etale.chart_chain_lemma
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:19.169979+00:00
-- url     : https://prove2.me/theorems/41c648b0-93ec-5319-891f-89f5fccc7c58
-- title:
--   Two quasi-finite flat charts of a smooth algebra are locally joined by a chain of charts differing in one coordinate
-- statement:
--   Let $K$ be algebraically closed, $B$ a finitely generated $K$-algebra smooth of relative dimension $d$, $f,g:K[x_1,\dots,x_d]\to B$ two $K$-algebra maps satisfying `ChartGood` (spectrum flat, quasi-finite, of finite presentation) and $q$ a closed point of $\operatorname{Spec}B$. There is a finitely generated $K$-algebra $B'$ over $B$ with $\operatorname{Spec}B'\to\operatorname{Spec}B$ an open immersion whose image contains $q$, such that the composites of $f$ and $g$ with $B\to B'$ are joined by a chain of `ChartGood` maps, two consecutive ones differing in at most one coordinate (`ChartChain`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.6 and its proof, p. 356. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chart_chain_lemma (K : Type) [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f g : MvPolynomial (Fin d) K →ₐ[K] B) (hf : ChartGood f) (hg : ChartGood g)
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra K B') (_ : Algebra B B') (_ : IsScalarTower K B B'),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B'))) ∧
      (∃ q' : PrimeSpectrum B', q'.comap (algebraMap B B') = q) ∧ Algebra.FiniteType K B' ∧
      ChartChain ((IsScalarTower.toAlgHom K B B').comp f) ((IsScalarTower.toAlgHom K B B').comp g) := by sorry
