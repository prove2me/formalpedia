-- Prove2me | solution 1 for WeilConjectures.Etale.openCounitLevels_id_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:57.868907+00:00
-- url     : https://prove2.me/submissions/e6520982-f3d1-46d3-aa8c-63361d896a23

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
import Theorems.hex_87.hex_94.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_right

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openCounitLevels_id_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

theorem shriekIdIso_hom_counit (X : Scheme.{0}) (B : SmallEtaleAbelianSheaf X) :
    (shriekIdIso X).hom.app B =
      (shriek (𝟙 X)).map ((restrIdIso X).inv.app B) ≫ (shriekAdj (𝟙 X)).counit.app B := by
  let A := shriekAdj (𝟙 X)
  let C := Adjunction.id.ofNatIsoRight (restrIdIso X).symm
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app A C B
  have hC : C.unit.app B = (restrIdIso X).inv.app B := by
    exact (TraceFormula.Glue.unit_ofNatIsoRight_app Adjunction.id (restrIdIso X).symm B).trans
      (Category.id_comp _)
  rw [hC] at h
  exact ((A.homEquiv B B).symm_apply_apply _).symm.trans
    ((congrArg (A.homEquiv B B).symm h).trans (A.homEquiv_counit B B _))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {Y : Scheme.{0}} (F : SmallEtaleAbelianSheaf Y)

theorem constIso_id_eq (B : Ab.{1}) : constIso (𝟙 Y) B = (smallEtalePullbackId Y).app (const Y B) := by
  ext1
  rw [constIso, smallEtalePullbackConstantIso_id]
  simp

end WeilConjectures.CurveTrace.Godement

open WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.CurveTrace.ParallelComponents.Comparison
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {k : Type}
  [Field k]
  [Finite k]
  {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k))
  [IsProper c]
  (U : X.Opens)
  {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type}
  [AddCommGroup M]
  [Finite M]
  (p : ℕ)
  [Fact p.Prime]
  [CharP k p]

variable [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.GaloisPush (pushComp_id_right)
open WeilConjectures.CurveTrace.Godement (constIso_id_eq)

local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem u_counit (X : Scheme.{0}) (N : SmallEtaleAbelianSheaf X) :
    (adj (𝟙 X)).counit.app N =
      (smallEtalePullback (𝟙 X)).map ((smallEtalePushforwardId X).hom.app N) ≫
        (smallEtalePullbackId X).hom.app N := by
  have k := conjugateEquiv_counit Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom N
  have e : conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom =
      (smallEtalePushforwardId X).inv :=
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _
  rw [e] at k
  rw [← cancel_epi ((smallEtalePullback (𝟙 X)).map ((smallEtalePushforwardId X).inv.app N)), k,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  simp

private theorem u_restr (X : Scheme.{0}) (N : SmallEtaleAbelianSheaf X) :
    (restrAdj (𝟙 X)).counit.app N =
      (restr (𝟙 X)).map ((smallEtalePushforwardId X).hom.app N) ≫ (restrIdIso X).hom.app N := by
  have h := Adjunction.leftAdjointUniq_hom_app_counit (restrAdj (𝟙 X)) (adj (𝟙 X)) N
  rw [← h]
  change (restrIsoPullback (𝟙 X)).hom.app _ ≫ _ = _
  rw [u_counit, ← Category.assoc, ← (restrIsoPullback (𝟙 X)).hom.naturality]
  simp [restrIdIso]

set_option maxHeartbeats 500000 in

private theorem u_alpha (X : Scheme.{0}) (N : SmallEtaleAbelianSheaf X) :
    (ShriekFin.alpha (𝟙 X)).app N ≫ (smallEtalePushforwardId X).hom.app N = (shriekIdIso X).hom.app N := by
  have hr : (ShriekFin.rho (𝟙 X)).inv.app N ≫ (restr (𝟙 X)).map ((smallEtalePushforwardId X).hom.app N) =
      (restrIdIso X).inv.app N := by
    rw [← cancel_mono ((restrIdIso X).hom.app N), Category.assoc, ← u_restr, Iso.inv_hom_id_app]
    exact (ShriekFin.rho (𝟙 X)).inv_hom_id_app N
  have hn := (shriekAdj (𝟙 X)).counit.naturality ((smallEtalePushforwardId X).hom.app N)
  rw [TraceFlat.shriekIdIso_hom_counit, ← hr]
  change (shriek (𝟙 X)).map ((ShriekFin.rho (𝟙 X)).inv.app N) ≫ (shriekAdj (𝟙 X)).counit.app _ ≫ _ = _
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) hn.symm

/-- The open counit of the identity -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (ν : ℕ) :
    (openCounitLevels ℓ (𝟙 X)).app ν =
      ((openFiniteModelHigherZeroIso (𝟙 X) (𝟙 X)).hom.app ((CurveTr.Dsh ℓ X).obj ν) :
          (RfShriek.higher (𝟙 X) (𝟙 X) 0).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
        eqToHom (congrArg (fun g => (smallEtalePushforward g).obj ((CurveTr.Dsh ℓ X).obj ν))
          (Category.comp_id (𝟙 X))) ≫
        (smallEtalePushforwardId X).hom.app ((CurveTr.Dsh ℓ X).obj ν) := by
  set F := (CurveTr.Dsh ℓ X).obj ν
  set L := (CurveTr.Lseq ℓ).obj ν
  have hk : (openCounitLevels ℓ (𝟙 X)).app ν =
      (higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
        (smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj F) ≫ (shriekIdIso X).hom.app F := by
    rw [TraceFlat.shriekIdIso_hom_counit]
    simp only [openCounitLevels, openCounitConst, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
      Category.id_comp, Category.comp_id, Functor.comp_obj, Functor.id_obj, Category.assoc, Functor.map_comp]
    simp only [restrIdIso, Iso.trans_inv, NatTrans.comp_app, Functor.map_comp, Category.assoc]
    have hc : (smallEtalePullbackConstantIso (𝟙 X)).inv.app L = (smallEtalePullbackId X).inv.app (const X L) := by
      have h0 := congrArg Iso.inv (constIso_id_eq (Y := X) L)
      simpa [constIso] using h0
    rw [hc]
    rfl
  have ht : (openFiniteModelHigherZeroIso (𝟙 X) (𝟙 X)).hom.app F =
      (higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
        (PF (𝟙 X)).map ((ShriekFin.clopenIso (𝟙 X)).hom.app F) ≫
        (smallEtalePushforwardComp (𝟙 X) (𝟙 X)).hom.app F := by
    simp [openFiniteModelHigherZeroIso]
  have hp : (smallEtalePushforwardComp (𝟙 X) (𝟙 X)).hom.app F ≫
      eqToHom (congrArg (fun g => (PF g).obj F) (Category.comp_id (𝟙 X))) =
      (smallEtalePushforwardId X).hom.app ((PF (𝟙 X)).obj F) := by
    have e := pushComp_id_right (𝟙 X) F
    rw [eqToHom_app] at e
    rw [← e, Iso.hom_inv_id_app_assoc]
  rw [hk, ht]
  simp only [Category.assoc]
  rw [reassoc_of% hp, (smallEtalePushforwardId X).hom.naturality_assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (u_alpha X F).symm)

end WeilConjectures.Etale
end

end
