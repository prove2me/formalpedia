-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.hfin_freeTerminal_HFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:15.290922+00:00
-- url     : https://prove2.me/submissions/f3d88ad4-0cb2-48bb-9cae-55411b84f30b

import Mathlib
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Theorems.hex_f4.hex_a7.Thm_WeilConjectures_PoincareDuality_TraceFK_freeTerminal_pullback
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
# Solution of `WeilConjectures.PoincareDuality.TraceFK.hfin_freeTerminal_HFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

theorem hfin_eq_extAdj {X Y : Scheme.{0}} (f : Y ⟶ X)
    (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (y : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X))
      ((smallEtalePushforward f).obj G) q) :
    HigherDirectImage.Res.hfin f G q y = (Ext.mk₀ (GabberAffine.tau f)).comp
      (extAdj (smallEtalePullbackPushforwardAdjunction f) _ G q y) (zero_add q) := by
  rw [HigherDirectImage.Res.hfin_apply, Gabber.res_apply, extAdj_apply,
    Ext.comp_assoc_of_third_deg_zero]

/-- Finite cohomology maps after the terminal free-sheaf comparison -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
    (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (y : SmallEtaleCohomology X ((smallEtalePushforward f).obj G) q) :
    HigherDirectImage.Res.hfin f G q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) ((smallEtalePushforward f).obj G) q y) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) G q (HFiniteEquiv f G q y) := by
  let eX := freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)
  let eY := freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)
  have he : GabberAffine.tau f ≫ (smallEtalePullback f).map eX.hom =
      eY.hom ≫ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv := by
    exact (Iso.eq_comp_inv (constIso f (AddCommGrpCat.of (ULift.{1} ℤ)))).2
      (freeTerminal_pullback f)
  rw [hfin_eq_extAdj]
  change (Ext.mk₀ (GabberAffine.tau f)).comp
      (extAdj (smallEtalePullbackPushforwardAdjunction f) _ G q
        ((Ext.mk₀ eX.hom).comp y (zero_add q))) (zero_add q) =
    (Ext.mk₀ eY.hom).comp
      ((Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        (extAdj (smallEtalePullbackPushforwardAdjunction f) _ G q y) (zero_add q))
      (zero_add q)
  simp only [extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, he,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end WeilConjectures.PoincareDuality.TraceFK
end

end
