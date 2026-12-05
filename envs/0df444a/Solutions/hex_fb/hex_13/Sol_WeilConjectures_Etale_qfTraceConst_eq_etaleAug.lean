-- Prove2me | solution 1 for WeilConjectures.Etale.qfTraceConst_eq_etaleAug
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:16:03.63452+00:00
-- url     : https://prove2.me/submissions/49171619-76cf-4c86-9722-633859dd7e1b

import Mathlib
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Theorems.hex_a7.hex_c0.Thm_WeilConjectures_Etale_etale_supportedTrace_eq_counit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.qfTraceConst_eq_etaleAug`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem qfTraceConst_app {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] (A : Ab.{1}) :
    (qfTraceConst c).app A =
      (higher c 0).map (constIso f A).inv ≫ (qfTrace c).app (const Y A) := by
  unfold qfTraceConst
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  exact congrArg ((higher c 0).map (constIso f A).inv ≫ ·)
    (Category.comp_id ((qfTrace c).app (const Y A)))

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem e6_qf {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)]
    (F : SmallEtaleAbelianSheaf Y) :
    (qfTrace c).app F =
      (higher c 0).map ((eqToHom (congrArg (fun m : X ⟶ Y ↦ smallEtalePullback m) c.fac.symm)).app F) ≫
        (higherDirectImageZeroIso c.p).hom.app ((shriek c.j).obj ((smallEtalePullback (c.j ≫ c.p)).obj F)) ≫
          (supportedTrace c.j c.p).app F := by
  simp only [qfTrace, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.id_comp]

private theorem e6_abs {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ W) [IsFinite p]
    (g : U ⟶ W) [Etale g] [Etale (j ≫ p)] (h : j ≫ p = g) (A : Ab.{1}) :
    (WeilConjectures.TraceFormula.Additivity.shriekEqIso h).inv.app (const U A) ≫
        (shriekCompFiniteIso j p).hom.app (const U A) ≫
        (higherDirectImageZeroIso p).inv.app ((shriek j).obj (const U A)) ≫
        (RfShriek.higher j p 0).map (constIso g A).inv ≫
        (RfShriek.higher j p 0).map
          ((eqToHom (congrArg (fun m : U ⟶ W ↦ smallEtalePullback m) h.symm)).app (const W A)) ≫
        (higherDirectImageZeroIso p).hom.app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const W A))) ≫
        (supportedTrace j p).app (const W A) =
      etaleAug g A := by
  subst h
  have hc := WeilConjectures.Etale.etale_supportedTrace_eq_counit j p (const W A)
  have hn : (higherDirectImageZeroIso p).inv.app ((shriek j).obj (const U A)) ≫
      (RfShriek.higher j p 0).map (constIso (j ≫ p) A).inv =
      (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (higherDirectImageZeroIso p).inv.app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const W A))) :=
    ((higherDirectImageZeroIso p).inv.naturality ((shriek j).map (constIso (j ≫ p) A).inv)).symm
  simp only [eqToHom_refl, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  change 𝟙 _ ≫ _ = _
  have hnat : (shriekCompFiniteIso j p).hom.app (const U A) ≫
      (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) =
      (shriek (j ≫ p)).map (constIso (j ≫ p) A).inv ≫
        (shriekCompFiniteIso j p).hom.app ((smallEtalePullback (j ≫ p)).obj (const W A)) :=
    ((shriekCompFiniteIso j p).hom.naturality (constIso (j ≫ p) A).inv).symm
  rw [Category.id_comp, ← Category.assoc ((higherDirectImageZeroIso p).inv.app _), hn, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← Category.assoc, hnat, Category.assoc, ← hc]
  simp only [etaleAug, Iso.trans_inv, Functor.map_comp, Category.assoc, Iso.app_inv]

/-- For an étale map with finite model, the degree-zero trace is the adjunction counit -/
theorem _root_.solution {U W : Scheme.{0}} (g : U ⟶ W) [Etale g] (m : Model g) [IsFinite m.p]
    [Etale (m.j ≫ m.p)] (A : Ab.{1}) :
    (WeilConjectures.TraceFormula.Additivity.shriekEqIso m.fac).inv.app (const U A) ≫
        (shriekCompFiniteIso m.j m.p).hom.app (const U A) ≫
        (higherDirectImageZeroIso m.p).inv.app ((shriek m.j).obj (const U A)) ≫
        (qfTraceConst m).app A =
      etaleAug g A := by
  have : Flat (m.j ≫ m.p) := inferInstance
  have : LocallyOfFinitePresentation (m.j ≫ m.p) := inferInstance
  rw [qfTraceConst_app, e6_qf]
  exact e6_abs m.j m.p g m.fac A

end WeilConjectures.Etale
end

end
