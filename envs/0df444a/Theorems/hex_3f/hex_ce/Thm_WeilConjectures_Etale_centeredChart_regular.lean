-- Prove2me | Theorems.hex_3f.hex_ce.Thm_WeilConjectures_Etale_centeredChart_regular
-- name    : WeilConjectures.Etale.centeredChart_regular
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:16.356168+00:00
-- url     : https://prove2.me/theorems/3fced36a-82cf-5f9d-ad28-a8678c89cf64
-- title:
--   The coordinates of a centred flat chart form a regular system of parameters
-- statement:
--   Let $K$ be a field, $B$ a finitely generated $K$-algebra smooth of relative dimension $d$, $f:K[x_1,\dots,x_d]\to B$ with $\operatorname{Spec}f$ flat, and $q$ a closed point with $f(x_i)\in q$ for all $i$. Then the images of $f(x_1),\dots,f(x_d)$ in $B_q$ form a regular sequence, and $\dim B_q=d$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.6 and its proof, p. 356; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.68.5 (tag 00LM), p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing RingTheory.Sequence
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.centeredChart_regular (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f : MvPolynomial (Fin d) K →ₐ[K] B) (hf : Flat (Spec.map (CommRingCat.ofHom f.toRingHom)))
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B)))
    (hz : ∀ i : Fin d, f (MvPolynomial.X i) ∈ q.asIdeal) :
    IsRegular (Localization.AtPrime q.asIdeal)
        (List.ofFn (fun i : Fin d ↦ algebraMap B (Localization.AtPrime q.asIdeal) (f (MvPolynomial.X i)))) ∧
      ringKrullDim (Localization.AtPrime q.asIdeal) = d := by sorry
