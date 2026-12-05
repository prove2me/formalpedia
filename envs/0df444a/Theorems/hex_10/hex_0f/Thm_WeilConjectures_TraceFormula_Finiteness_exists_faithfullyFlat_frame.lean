-- Prove2me | Theorems.hex_10.hex_0f.Thm_WeilConjectures_TraceFormula_Finiteness_exists_faithfullyFlat_frame
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_faithfullyFlat_frame
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:39.458502+00:00
-- url     : https://prove2.me/theorems/100f8697-36fd-55b7-9cac-6b90aa488d58
-- title:
--   A locally framed sheaf on an affine scheme has a frame on one étale cover
-- statement:
--   Let $Z\cong\operatorname{Spec}R$ and $L$ locally framed with values in $M_0$. Then there are a faithfully flat étale $R$-algebra $S$ and a frame of $L$ over $\operatorname{Spec}S$ with values in $M_0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀]

theorem WeilConjectures.TraceFormula.Finiteness.exists_faithfullyFlat_frame (hL : LocFramed L M₀) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (x : M₀ →+ Γs L (obj θ S)), IsFrame x := by sorry
