-- Prove2me | Theorems.hex_1e.hex_4a.Thm_WeilConjectures_Etale_isConstructibleTorsion_RfShriek_higher_elemFib
-- name    : WeilConjectures.Etale.isConstructibleTorsion_RfShriek_higher_elemFib
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:52:11.475974+00:00
-- url     : https://prove2.me/theorems/1e4a50a2-12a4-5210-baf5-5867ac000fc0
-- title:
--   $R^qf_!(j_!\Lambda)$ is constructible for an elementary fibration
-- statement:
--   An elementary fibration datum $D$ over a finitely generated algebra $A$ over a perfect field $K$, with $\ell$ invertible in $A$, consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Let $e:W\to X$ be a quasi-compact open immersion and $j:V\to W$ étale, separated and quasi-compact. Then $R^qf_*e_!\Lambda_j$ is a constructible torsion sheaf on $\operatorname{Spec}A$ for all $q,\nu$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.3.6, PDF p. 235. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83–84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.isConstructibleTorsion_RfShriek_higher_elemFib (ℓ : ℕ)
    [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (hℓ : IsUnit (ℓ : A))
    (D : WeilConjectures.P1Proper.ElemFib.ElemFibData A) {W V : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] [QuasiCompact e] (j : V ⟶ W) [Etale j] [IsSeparated j] [QuasiCompact j]
    (ν q : ℕ) :
    IsConstructibleTorsion ((WeilConjectures.Etale.RfShriek.higher e D.f q).obj
      (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) := by sorry
