-- Prove2me | Theorems.hex_37.hex_26.Thm_WeilConjectures_Etale_diesLocally_A1_one_of_H1
-- name    : WeilConjectures.Etale.diesLocally_A1_one_of_H1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:53.311015+00:00
-- url     : https://prove2.me/theorems/3726918e-a2c9-58da-8ad8-219d27897074
-- title:
--   Local vanishing of $H^1$ for the affine line over a strictly henselian ring
-- statement:
--   For $t:\operatorname{Spec}K\to\operatorname{Spec}A$, $f:X\to\operatorname{Spec}A$ and a geometric point $a:\operatorname{Spec}\Omega\to X$, the Milnor fibre ring (Lean `milnorRing t f a`) is the colimit of $\Gamma(N,\mathcal O)\otimes_AK$ over the étale neighbourhoods $N$ of $a$, i.e. $\mathcal O^{sh}_{X,a}\otimes_AK$; `DiesLocally t f a Λ v` says that for every étale neighbourhood $N\to X$ of $a$, every class in $H^v(N\times_AK,\Lambda)$ vanishes on $N'\times_AK$ for some étale neighbourhood $N'\to N$ of $a$. `HasFiniteTypeModel A` says that $A$ is isomorphic to the strict henselization of a scheme locally of finite type over a perfect field at a geometric point. Let $A$ be a noetherian strictly henselian local ring with a finite type model, $\ell$ invertible in $A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ with $K$ separably closed and algebraic over the image of $A$, and $a$ a geometric point of $\mathbb A^1_A$ whose image is a closed point lying over the closed point of $\operatorname{Spec}A$. Then `DiesLocally t (𝔸¹_A → Spec A) a (ℤ/ℓ^{ν+1}) 1` holds.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, proof of Theorem 2.1 and Proposition 2.3, pp. 58–60 (PDF pp. 63–65). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity (passage from I 7.7 to the main theorem), pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.diesLocally_A1_one_of_H1 (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsNoetherianRing A]
    (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
    {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
    (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
    (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
    (hK : IsAlgOver (baseK t).hom) :
    DiesLocally t (piA1 A) a (Lam.{0} ℓ ν) 1 := by sorry
