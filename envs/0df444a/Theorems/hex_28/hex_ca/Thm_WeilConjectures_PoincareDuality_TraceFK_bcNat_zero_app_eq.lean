-- Prove2me | Theorems.hex_28.hex_ca.Thm_WeilConjectures_PoincareDuality_TraceFK_bcNat_zero_app_eq
-- name    : WeilConjectures.PoincareDuality.TraceFK.bcNat_zero_app_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:46.262947+00:00
-- url     : https://prove2.me/theorems/28ca82ee-3d92-5331-8b0f-4890d6036259
-- title:
--   Component of the base-change natural transformation in degree zero
-- statement:
--   For a cartesian square of schemes $hP$ and an abelian sheaf $G$, the component at $G$ of the base-change natural transformation of $R^0$ is the base change map of $G$ in degree zero.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
variable [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
variable (A : Ab.{1})
omit [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]

theorem WeilConjectures.PoincareDuality.TraceFK.bcNat_zero_app_eq (G : SmallEtaleAbelianSheaf P) :
    (higherDirectImageBaseChangeNat hP 0).app G = higherDirectImageBaseChange hP 0 G := by sorry
