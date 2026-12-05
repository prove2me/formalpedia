-- Prove2me | Theorems.hex_3a.hex_7d.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frame_descG
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_frame_descG
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:55.633621+00:00
-- url     : https://prove2.me/theorems/3a7d8142-6fba-5d99-97bf-799068a27016
-- title:
--   A frame descends along a faithfully flat étale cover
-- statement:
--   Let $Z\cong\operatorname{Spec}R$, $S$ a faithfully flat étale $R$-algebra and $x$ a frame of $L$ over $\operatorname{Spec}S$ with values in a finite abelian group $M_0$. Then there is a frame $z$ of $L$ over $\operatorname{Spec}$`Cf` whose restriction along `pf` is `zS`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_7b.Def_WeilConjectures_TraceFormula_FinitenessCoverAffine

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S]
  {x : M₀ →+ Γs L (obj θ S)}
variable [Module.FaithfullyFlat R S]

theorem WeilConjectures.TraceFormula.Finiteness.exists_frame_descG (hx : IsFrame x) :
    ∃ z : M₀ →+ Γs L (obj θ (Cf hx)), IsFrame z ∧ frRes z (pf hx) = zS hx := by sorry
