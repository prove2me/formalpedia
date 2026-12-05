-- Prove2me | Theorems.hex_15.hex_9e.Thm_WeilConjectures_Etale_exists_away_charts_good
-- name    : WeilConjectures.Etale.exists_away_charts_good
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:34.971831+00:00
-- url     : https://prove2.me/theorems/159eea7e-56df-5e44-b74f-3a08c8153d28
-- title:
--   A common basic open on which finitely many centred charts are flat and quasi-finite
-- statement:
--   Let $K$ be a field, $B$ a finitely generated $K$-algebra smooth of relative dimension $d$, $q$ a closed point, and $(h_k)_{k\in\iota}$ a finite family of $K$-algebra maps $K[x_1,\dots,x_d]\to B$ centred at $q$ ($h_k(x_i)\in q$) such that, for each $k$, the images of $h_k(x_1),\dots,h_k(x_d)$ in $B_q$ form a regular sequence. Then there is $t\in B\setminus q$ such that each composite $K[x]\to B\to B_t$ satisfies `ChartGood`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.6 and its proof, p. 356; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.128.2 (tag 07DY), p. 319, and Theorem 10.123.12 (tag 00Q9), p. 301. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry RingTheory.Sequence
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.exists_away_charts_good (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    {ι : Type} [Finite ι] (h : ι → (MvPolynomial (Fin d) K →ₐ[K] B))
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ k i, h k (MvPolynomial.X i) ∈ q.asIdeal)
    (hreg : ∀ k, IsRegular (Localization.AtPrime q.asIdeal)
      (List.ofFn (fun i : Fin d ↦ algebraMap B (Localization.AtPrime q.asIdeal) (h k (MvPolynomial.X i))))) :
    ∃ t : B, t ∉ q.asIdeal ∧
      ∀ k, ChartGood ((IsScalarTower.toAlgHom K B (Localization.Away t)).comp (h k)) := by sorry
