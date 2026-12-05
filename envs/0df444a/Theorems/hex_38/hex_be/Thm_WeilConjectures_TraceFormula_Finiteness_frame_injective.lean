-- Prove2me | Theorems.hex_38.hex_be.Thm_WeilConjectures_TraceFormula_Finiteness_frame_injective
-- name    : WeilConjectures.TraceFormula.Finiteness.frame_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:58:09.360302+00:00
-- url     : https://prove2.me/theorems/38be74e0-75bc-50e7-a6c5-e339c93f18ea
-- title:
--   Maps to the descended cover are determined by the pulled-back frame
-- statement:
--   Let $z$ be a frame of $L$ over $\operatorname{Spec}$`Cf` restricting to `zS` along `pf`. Two maps $t_1,t_2$ from an étale $W$ to $\operatorname{Spec}$`Cf` with the same restriction of $z$ are equal.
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
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

theorem WeilConjectures.TraceFormula.Finiteness.frame_injective (hx : IsFrame x) {z : M₀ →+ Γs L (obj θ (Cf hx))}
    (hz : frRes z (pf hx) = zS hx) {W : Z.Etale} (t₁ t₂ : W ⟶ obj θ (Cf hx))
    (h : frRes z t₁ = frRes z t₂) : t₁ = t₂ := by sorry
