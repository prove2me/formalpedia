-- Prove2me | solution 1 for WeilConjectures.CurveTrace.pullback_constant_homEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:39.239418+00:00
-- url     : https://prove2.me/submissions/0546f2a9-439c-40d8-9f28-f4c11daf73dd

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.pullback_constant_homEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem homEquiv_leftAdjointUniq_inv_comp
    {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    {A : C} {B : D} (x : L.obj A ⟶ B) :
    b.homEquiv A B ((a.leftAdjointUniq b).inv.app A ≫ x) = a.homEquiv A B x := by
  rw [b.homEquiv_unit, ← a.homEquiv_leftAdjointUniq_hom_app b A,
    ← a.homEquiv_naturality_right]
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  (A : Ab.{1}) (F : SmallEtaleAbelianSheaf Y) (x : const Y A ⟶ F)

/-- Global sections of a pullback from a map out of a constant sheaf -/
theorem _root_.solution :
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv A
      ((smallEtalePullback f).obj F) ((constIso f A).inv ≫ (smallEtalePullback f).map x) =
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A F x ≫
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app
        (op (⊤_ SmallEtaleSite Y)) ≫
      (smallEtalePushforwardTerminalSectionsIso f).hom.app ((smallEtalePullback f).obj F) := by
  let a := ((constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).comp
    (smallEtalePullbackPushforwardAdjunction f)).ofNatIsoRight
      (smallEtalePushforwardTerminalSectionsIso f)
  let b := constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal
  change b.homEquiv A ((smallEtalePullback f).obj F)
    ((a.leftAdjointUniq b).inv.app A ≫ (smallEtalePullback f).map x) = _
  rw [homEquiv_leftAdjointUniq_inv_comp]
  dsimp only [a]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply]
  change (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A _
      ((smallEtalePullbackPushforwardAdjunction f).homEquiv _ _ ((smallEtalePullback f).map x)) ≫ _ = _
  have hP : (smallEtalePullbackPushforwardAdjunction f).homEquiv _ _
      ((smallEtalePullback f).map x) = x ≫ (smallEtalePullbackPushforwardAdjunction f).unit.app F := by
    rw [Adjunction.homEquiv_unit]
    exact ((smallEtalePullbackPushforwardAdjunction f).unit.naturality x).symm
  rw [hP, Adjunction.homEquiv_naturality_right]
  rfl
end WeilConjectures.CurveTrace
end

end
