-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.suppIn_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:14.93236+00:00
-- url     : https://prove2.me/submissions/13bc9614-3815-4bcb-a3c2-4587d5a137e6

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_71.hex_78.Def_WeilConjectures_TraceFormula_FinitenessCdCurveFinSupp
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.suppIn_shriek`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

set_option maxHeartbeats 800000 in

/-- Removing one point from the support by extension by zero -/
theorem _root_.solution {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] {x : X}
    (hi : Set.range i = {x}) {S : Set X} {T : SmallEtaleAbelianSheaf X}
    (hT : SuppIn T (insert x S)) :
    SuppIn ((shriek (jCompl i)).obj ((restr (jCompl i)).obj T)) S := by
  intro V hV
  have : AlgebraicGeometry.Etale V.hom := V.prop
  let j := jCompl i
  let g' := pullback.fst j V.hom
  let j' := pullback.snd j V.hom
  have hz : IsZero ((restr (g' ≫ j)).obj T) := isZero_of_subsingleton_sections fun W ↦
    hT _ fun w ↦ by
      change (W.hom ≫ g' ≫ j) w ∉ insert x S
      rw [Set.mem_insert_iff, not_or]
      constructor
      · intro h
        have hmem : (W.hom ≫ g' ≫ j) w ∈ Set.range j :=
          ⟨(W.hom ≫ g') w, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩
        rw [Scheme.Opens.range_ι] at hmem
        exact hmem (by rw [hi, h]; rfl)
      · have e : W.hom ≫ g' ≫ j = (W.hom ≫ j') ≫ V.hom := by
          rw [Category.assoc, pullback.condition]
        rw [e, Scheme.Hom.comp_apply]
        exact hV _
  have h1 : IsZero ((restr g').obj ((restr j).obj T)) := hz.of_iso ((restrCompIso g' j).app T).symm
  have h2 : IsZero ((smallEtalePullback g').obj ((restr j).obj T)) :=
    h1.of_iso ((restrIsoPullback g').app _).symm
  have h3 : IsZero ((shriek j').obj ((smallEtalePullback g').obj ((restr j).obj T))) :=
    Functor.map_isZero _ h2
  have h4 : IsZero ((smallEtalePullback V.hom).obj ((shriek j).obj ((restr j).obj T))) :=
    h3.of_iso ((shriekBaseChangeIso j V.hom).app _)
  have h5 : IsZero ((restr V.hom).obj ((shriek j).obj ((restr j).obj T))) :=
    h4.of_iso ((restrIsoPullback V.hom).app _)
  let F := (shriek j).obj ((restr j).obj T)
  have h6 : Subsingleton (ToType (F.obj.obj (op ((etaleMap V.hom).obj (termObj V.left))))) :=
    subsingleton_sections_of_isZero h5 (termObj V.left)
  have hinj : Function.Injective (F.obj.map (TorsionColim.isoTop V).hom.op) := fun a b h ↦ by
    have := congrArg (F.obj.map (TorsionColim.isoTop V).inv.op) h
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id] at this
  exact hinj.subsingleton

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

end WeilConjectures.TraceFormula.Finiteness
end

end
