-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.shriekStalkGenerator_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:34.265582+00:00
-- url     : https://prove2.me/submissions/3e7508cf-aa48-460b-ad85-fcaaa0696a59

import Mathlib
import Definitions.hex_2f.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekStalkSpanning

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.shriekStalkGenerator_hom_ext`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.shriekShComparison WeilConjectures.Etale.TraceFlat.shriekStalk_preSummand from Definitions.hex_2f.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekStalkSpanning

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat
open private shriekShComparison shriekStalk_preSummand from Definitions.hex_2f.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekStalkSpanning

variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in

/-- The stalk generators span the stalk of $j_!G$ -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf U)
    {A : Ab.{1}} {r q : (Scheme.pointSmallEtale s).sheafFiber.obj ((shriek j).obj G) ⟶ A}
    (h : ∀ t : FibPt j s, shriekStalkGenerator j s t G ≫ r = shriekStalkGenerator j s t G ≫ q) :
    r = q := by
  let ψ := Scheme.pointSmallEtale s
  let η := toSheafify (smallEtaleSiteTopology X) (shriekPre j G.obj)
  let α := (shriekShComparison j).hom.app G
  let e := ψ.presheafFiber.map η ≫ ψ.sheafFiber.map α
  have : IsIso (ψ.presheafFiber.map η) := inferInstanceAs
    (IsIso (ψ.presheafFiber.map (toSheafify (smallEtaleSiteTopology X) (shriekPre j G.obj))))
  have : IsIso (ψ.sheafFiber.map α) := inferInstanceAs
    (IsIso (ψ.sheafFiber.map ((shriekShComparison j).hom.app G)))
  let E := (asIso (ψ.presheafFiber.map η)) ≪≫
    ψ.sheafFiber.mapIso ((shriekShComparison j).app G)
  have : Epi e := inferInstanceAs (Epi E.hom)
  apply (cancel_epi e).mp
  apply ψ.presheafFiber_hom_ext
  intro W x
  refine Sigma.hom_ext _ _ (fun φ ↦ ?_)
  have k := shriekStalk_preSummand j s G W x φ
  dsimp only at k
  have kr := congrArg (fun m ↦ m ≫ r) k
  have kq := congrArg (fun m ↦ m ≫ q) k
  let t : FibPt j s := ⟨x.left ≫ φ.val, (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ x.left ≫ k) φ.property).trans (Over.w x))⟩
  let y : (Scheme.pointSmallEtale t.val).fiber.obj (liftObj j W φ) := Over.homMk x.left rfl
  have ht := congrArg (fun m ↦ (Scheme.pointSmallEtale t.val).toPresheafFiber
    (liftObj j W φ) y G.obj ≫ m) (h t)
  simp only [Category.assoc] at kr kq ht
  simpa only [e, Category.assoc] using kr.trans (ht.trans kq.symm)

end WeilConjectures.Etale.TraceFlat
end

end
