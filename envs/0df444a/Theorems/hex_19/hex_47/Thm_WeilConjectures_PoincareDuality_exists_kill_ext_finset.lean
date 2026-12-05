-- Prove2me | Theorems.hex_19.hex_47.Thm_WeilConjectures_PoincareDuality_exists_kill_ext_finset
-- name    : WeilConjectures.PoincareDuality.exists_kill_ext_finset
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:55:15.505236+00:00
-- url     : https://prove2.me/theorems/19470df4-5b95-51b2-a7a7-88723ba46952
-- title:
--   Killing finitely many Ext classes on a neighbourhood
-- statement:
--   For $U$ locally noetherian, $V$ affine étale over $U$ with a point $v$, and a finite set of classes in $\mathrm{Ext}^s$ out of the generator sheaf $j_!\Lambda_\nu$, there is an étale neighbourhood of $v$ on which all of them die.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem WeilConjectures.PoincareDuality.exists_kill_ext_finset {U : Scheme.{0}} [IsLocallyNoetherian U] (s ν : ℕ) {V : Scheme.{0}}
    [IsAffine V] (j : V ⟶ U) [AlgebraicGeometry.Etale j] (v : V)
    (S : Finset (Ext (shriekGen ℓ j ν) (qSh ℓ U) (s + 1))) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : AlgebraicGeometry.Etale h), IsAffine W ∧ v ∈ Set.range h ∧
      ∀ y ∈ S, (Ext.mk₀ (shriekGenMap ℓ j h ν)).comp y (zero_add (s + 1)) = 0 := by sorry
