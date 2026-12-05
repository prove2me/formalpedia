-- Prove2me | Theorems.hex_3e.hex_1c.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_comp_of_coordinates
-- name    : WeilConjectures.Etale.TraceFlat.fibreWeight_comp_of_coordinates
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:33.072845+00:00
-- url     : https://prove2.me/theorems/3e1c5b7d-0254-5fc8-a8a0-d4dea74b04d5
-- title:
--   Fibre weights multiply for a finite tower over an algebraically closed field, in coordinates
-- statement:
--   Let $K$ be algebraically closed, $K\to R\to S$ finite with $R\to S$ flat, and $f:X\to Y$, $g:Y\to\operatorname{Spec}K$ finite with $X\cong\operatorname{Spec}S$, $Y\cong\operatorname{Spec}R$ compatibly (universe $0$). For a fibre point $t$ of $g$ and a fibre point $w$ of $f$ over $t$, the weight of $w$ for $g\circ f$ is the weight of $t$ times the weight of $w$ for $f$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K R S : Type} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra R K] [IsScalarTower K R K]
  [Module.Finite K R] [Module.Finite K S] [Module.Finite R S] [Module.Flat R S]
local notation "fA" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "gA" => Spec.map (CommRingCat.ofHom (algebraMap K R))
local notation "cA" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "aA" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "one" => 𝟙 (Spec (CommRingCat.of K))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.fibreWeight_comp_of_coordinates {X Y : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) [IsFinite f] [IsFinite g]
    (ex : X ≅ Spec (.of S)) (ey : Y ≅ Spec (.of R))
    (hf : ex.hom ≫ fA = f ≫ ey.hom) (hg : ey.hom ≫ gA = g)
    (hc : ex.hom ≫ cA = f ≫ g)
    (t : FibPt g one) (w : FibPt f t.val) (ht : t.val ≫ ey.hom = aA) :
    fibreWeight (f ≫ g) one ⟨w.val,
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) w.property).trans t.property)⟩ =
      fibreWeight g one t * fibreWeight f t.val w := by sorry
