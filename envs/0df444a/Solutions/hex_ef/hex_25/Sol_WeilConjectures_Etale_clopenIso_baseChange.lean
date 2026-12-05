-- Prove2me | solution 1 for WeilConjectures.Etale.clopenIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:26.171262+00:00
-- url     : https://prove2.me/submissions/805c305d-491b-4011-92a3-4bee08f789dd

import Mathlib
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.clopenIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.ShriekFin (clopenIso rho)
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.BC7pk1

private theorem key_abstract {𝒞 : Type*} [Category* 𝒞] {A0 A1 B0 B1 D0 D1 E : 𝒞}
    {rcm : A1 ⟶ B0} {rbc : B0 ⟶ B1} {ρ'h : B1 ⟶ A0} {r'B : B1 ⟶ D1} {ε' : D1 ⟶ A0}
    {r'A : B0 ⟶ D0} {pbc : D0 ⟶ D1} {ur : A1 ⟶ E} {sq : E ⟶ D0} {sqi : D0 ⟶ E}
    {uεP : E ⟶ A0} {uρh : A1 ⟶ A0}
    (R3 : ρ'h = r'B ≫ ε') (R5 : rbc ≫ r'B = r'A ≫ pbc) (R1 : rcm ≫ r'A = ur ≫ sq)
    (R4 : sqi ≫ uεP = pbc ≫ ε') (hsq : sq ≫ sqi = 𝟙 _) (R2 : ur ≫ uεP = uρh) :
    rcm ≫ rbc ≫ ρ'h = uρh := by
  rw [R3, reassoc_of% R5, reassoc_of% R1, ← R4, reassoc_of% hsq, R2]

private theorem k1_abstract {𝒜 ℬ 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒟]
    (I : 𝒜 ⥤ 𝒟) (J' : ℬ ⥤ 𝒟) {a0 a1 a2 : 𝒜} {b0 b1 b2 b3 : ℬ} {d0 : 𝒟}
    {Jρi : a0 ⟶ a1} {εj : a1 ⟶ a2} {bc : I.obj a2 ⟶ d0} {sC : I.obj a0 ⟶ J'.obj b0}
    {sC1 : I.obj a1 ⟶ J'.obj b1} {Uρi : b0 ⟶ b1} {rcm : b1 ⟶ b2} {rbc : b2 ⟶ b3}
    {ε'1 : J'.obj b2 ⟶ I.obj a2} {ε'2 : J'.obj b3 ⟶ d0} {ρ'i : b0 ⟶ b3}
    (hSC : sC1 ≫ J'.map rcm ≫ ε'1 = I.map εj) (hN1 : I.map Jρi ≫ sC1 = sC ≫ J'.map Uρi)
    (hN2 : ε'1 ≫ bc = J'.map rbc ≫ ε'2) (hK : Uρi ≫ rcm ≫ rbc = ρ'i) :
    I.map (Jρi ≫ εj) ≫ bc = sC ≫ J'.map ρ'i ≫ ε'2 := by
  have hK' : J'.map Uρi ≫ J'.map rcm ≫ J'.map rbc = J'.map ρ'i := by
    rw [← J'.map_comp, ← J'.map_comp, hK]
  rw [I.map_comp, Category.assoc, ← hSC]
  simp only [Category.assoc]
  rw [reassoc_of% hN1, hN2, reassoc_of% hK']

end WeilConjectures.Etale.BC7pk1

namespace WeilConjectures.Etale

open BC7pk1

set_option backward.isDefEq.respectTransparency.types false in

/-- $j_!\cong j_*$ for an open and closed immersion commutes with base change -/
theorem _root_.solution {U P U' P' : Scheme.{0}} (j : U ⟶ P) (j' : U' ⟶ P')
    [IsOpenImmersion j] [IsClosedImmersion j] [IsOpenImmersion j'] [IsClosedImmersion j']
    {i : P' ⟶ P} {u : U' ⟶ U} (hJ : IsPullback u j' j i) (F : SmallEtaleAbelianSheaf U) :
    (smallEtalePullback i).map ((clopenIso j).hom.app F) ≫ (bcMap hJ).app F =
      (shriekCartesianIso j i u j' hJ).hom.app F ≫
        (clopenIso j').hom.app ((smallEtalePullback u).obj F) := by
  have hR3 : (rho j').hom.app ((smallEtalePullback u).obj F) =
      (restrIsoPullback j').hom.app
          ((smallEtalePushforward j').obj ((smallEtalePullback u).obj F)) ≫
        (smallEtalePullbackPushforwardAdjunction j').counit.app ((smallEtalePullback u).obj F) :=
    (Adjunction.leftAdjointUniq_hom_app_counit (restrAdj j')
      (smallEtalePullbackPushforwardAdjunction j') ((smallEtalePullback u).obj F)).symm
  have hR2 : (restrIsoPullback j).hom.app ((smallEtalePushforward j).obj F) ≫
      (smallEtalePullbackPushforwardAdjunction j).counit.app F = (rho j).hom.app F :=
    Adjunction.leftAdjointUniq_hom_app_counit (restrAdj j)
      (smallEtalePullbackPushforwardAdjunction j) F
  have hR2' : (smallEtalePullback u).map
        ((restrIsoPullback j).hom.app ((smallEtalePushforward j).obj F)) ≫
      (smallEtalePullback u).map ((smallEtalePullbackPushforwardAdjunction j).counit.app F) =
        (smallEtalePullback u).map ((rho j).hom.app F) := by
    rw [← Functor.map_comp, hR2]
  have hR5 : (restr j').map ((bcMap hJ).app F) ≫
      (restrIsoPullback j').hom.app
        ((smallEtalePushforward j').obj ((smallEtalePullback u).obj F)) =
        (restrIsoPullback j').hom.app
            ((smallEtalePullback i).obj ((smallEtalePushforward j).obj F)) ≫
          (smallEtalePullback j').map ((bcMap hJ).app F) :=
    (restrIsoPullback j').hom.naturality ((bcMap hJ).app F)
  have hR1 := restrCartesianMate_eq_sqPullIso j i u j' hJ ((smallEtalePushforward j).obj F)
  have hR4 := WeilConjectures.CurveTrace.Trace.Curve.FinalMate.bcMap_counit_eq_sq hJ F
  have hsq := (sqPullIso j i j' u hJ.w.symm).hom_inv_id_app ((smallEtalePushforward j).obj F)
  have hK0 := key_abstract hR3 hR5 hR1 hR4 hsq hR2'
  have hK : (smallEtalePullback u).map ((rho j).inv.app F) ≫
      (restrCartesianMate j i u j' hJ).app ((smallEtalePushforward j).obj F) ≫
        (restr j').map ((bcMap hJ).app F) =
      (rho j').inv.app ((smallEtalePullback u).obj F) := by
    rw [← cancel_mono ((rho j').hom.app ((smallEtalePullback u).obj F)), Category.assoc,
      Category.assoc, hK0, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Iso.inv_hom_id_app]
    rfl
  have hSC := shriekCartesian_counit j i u j' hJ ((smallEtalePushforward j).obj F)
  have hN1 : (smallEtalePullback i).map ((shriek j).map ((rho j).inv.app F)) ≫
      (shriekCartesianIso j i u j' hJ).hom.app ((restr j).obj ((smallEtalePushforward j).obj F)) =
        (shriekCartesianIso j i u j' hJ).hom.app F ≫
          (shriek j').map ((smallEtalePullback u).map ((rho j).inv.app F)) :=
    (shriekCartesianIso j i u j' hJ).hom.naturality ((rho j).inv.app F)
  have hN2 : (shriekAdj j').counit.app ((smallEtalePullback i).obj ((smallEtalePushforward j).obj F)) ≫
      (bcMap hJ).app F =
        (shriek j').map ((restr j').map ((bcMap hJ).app F)) ≫
          (shriekAdj j').counit.app
            ((smallEtalePushforward j').obj ((smallEtalePullback u).obj F)) :=
    ((shriekAdj j').counit.naturality ((bcMap hJ).app F)).symm
  exact k1_abstract (smallEtalePullback i) (shriek j') hSC hN1 hN2 hK

end WeilConjectures.Etale
end

end
