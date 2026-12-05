-- Prove2me | solution 1 for WeilConjectures.Etale.varThree_degreeZero_restrict_open_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T06:19:50.293489+00:00
-- url     : https://prove2.me/submissions/e9fb9e66-49b4-4cca-a377-0cb1884c3016

import Mathlib
import Theorems.hex_4b.hex_f5.Thm_WeilConjectures_Etale_lerayShriekCorner_open_qfTraceConst

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.varThree_degreeZero_restrict_open_of_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem restriction_eval_eq {E Q H : Type*} (left : E → H) (right : Q → H)
    {e e' : E} {q q' : Q} (he : e = e') (hq : q = q') (h : left e' = right q') :
    left e = right q :=
  (congrArg left he).trans (h.trans (congrArg right hq).symm)

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) in degree zero along an open immersion (restriction of the chart trace) -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {W X T : Scheme.{0}} (w : T ⟶ Spec (.of K)) (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ T} [Flat uW] [LocallyOfFinitePresentation uW] (huW : ι ≫ u = uW)
    [LocallyOfFiniteType (a.p ≫ w)]
    [TopologicalSpace.NoetherianSpace W] [IsLocallyNoetherian T]
    (hq : LocallyProjective K a.p) (hr : LocallyProjective K (𝟙 X))
    (h : (ι ≫ a.j) ≫ a.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(T, ⊤)))
    (hG : LerayLevelDiagram (CurveTr.Dsh ℓ W ⋙ Sp (SmallEtaleAbelianSheaf W) 0))
    [∀ ν, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (ν : ℕ) (m : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ m).obj
      ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν))) = 0) (ν : ℕ)
    (E : CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0)) ≅
      CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher a.j a.p (2 * 0))
    (hE : E = lerayShriekCorner w (ι ≫ a.j) a.p a.j a.p ι (𝟙 X) hq hq hr h 0 0 ℓ hd hS (CurveTr.Dsh ℓ W) hG ht)
    (Q : Const W ⋙ RfShriek.higher (ι ≫ a.j) a.p 0 ⟶ Const T)
    (hQ : Q = qfTraceConst
      ({ P := a.P, j := ι ≫ a.j, p := a.p,
         fac := by rw [Category.assoc, a.fac, huW] } : Model uW)) :
    E.hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
          ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      Q.app ((CurveTr.Lseq ℓ).obj ν) := by
  let left (e : CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0)) ≅
      CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher a.j a.p (2 * 0)) :
      (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶
        (Const T).obj ((CurveTr.Lseq ℓ).obj ν) :=
    e.hom.app ν ≫ (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
      ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _)
  let right (q : Const W ⋙ RfShriek.higher (ι ≫ a.j) a.p 0 ⟶ Const T) :
      (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶
        (Const T).obj ((CurveTr.Lseq ℓ).obj ν) :=
    q.app ((CurveTr.Lseq ℓ).obj ν)
  have key := lerayShriekCorner_open_qfTraceConst ℓ w ι a huW hq hr h hd hS hG ht ν
  exact restriction_eval_eq left right hE hQ key

end WeilConjectures.Etale
end

end
