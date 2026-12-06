-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.finite_H_of_push
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:47:18.252103+00:00
-- url     : https://prove2.me/submissions/d8af99d7-47c2-4b95-8776-b4df80919b9e

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
import Theorems.hex_67.hex_4d.Thm_WeilConjectures_TraceFormula_ModEll_FinGood_of_bounded
import Theorems.hex_ad.hex_28.Thm_WeilConjectures_TraceFormula_ModEll_finGood_single
import Theorems.hex_63.hex_51.Thm_WeilConjectures_TraceFormula_ModEll_finite_H_of_finGood_push

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.finite_H_of_push`

SGA 4, Exp. XIV, 1.9; The Stacks Project, Étale Cohomology, Proposition 59.54.2 (Tag 03QC). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
  FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Hom

variable {X : Scheme.{0}}

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- **Leray, finiteness** (SGA 4 XIV 1.9; Stacks 03QC): if `R^b f_* F = 0` for `b > B` and `H^a(X, R^b f_* F)` is finite
for all `a, b`, then `H^q(Y, F)` is finite for every `q`. -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf Y) (B : ℕ)
    (hz : ∀ b : ℕ, B < b → IsZero ((higherDirectImage f b).obj F))
    (hfin : ∀ b a : ℕ, Finite (((higherDirectImage f b).obj F).H a)) (q : ℕ) :
    Finite (F.H q) := by
  let R := injectiveResolution F
  let K := Q.obj ((cxPush f).obj R.cochainComplex)
  have hGE : K.IsGE 0 := inferInstance
  have hLE : K.IsLE (0 + (B : ℕ)) := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = i := ⟨i.toNat, by omega⟩
    exact (hz b (by omega)).of_iso (homologyPushIso f R b)
  refine finite_H_of_finGood_push f R ?_ q
  refine FinGood.of_bounded (VT (topEtale X)) (fun A ↦ ∀ m : ℕ, Finite (A.H m))
    (fun e hA m ↦ (Finite.of_equiv _ (HIsoEquiv e m))) (fun A n hA ↦ finGood_single hA n)
    B K 0 hGE hLE fun i hi _ m ↦ ?_
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = i := ⟨i.toNat, by omega⟩
  exact Finite.of_equiv _ (HIsoEquiv (homologyPushIso f R b).symm m)

end Leray

section Shift

variable {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)

end Shift

end WeilConjectures.TraceFormula.ModEll
