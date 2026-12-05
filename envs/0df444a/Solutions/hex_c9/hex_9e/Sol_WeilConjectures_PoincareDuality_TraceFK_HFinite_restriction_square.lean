-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.HFinite_restriction_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:13.509703+00:00
-- url     : https://prove2.me/submissions/350f7344-af63-4d1f-a963-5b0d97bd12de

import Mathlib
import Definitions.hex_70.hex_cd.Def_WeilConjectures_HigherDirectImage_CurveResBCHeavy
import Theorems.hex_d0.hex_71.Thm_WeilConjectures_PoincareDuality_TraceFK_hfin_freeTerminal_HFinite
import Theorems.hex_60.hex_45.Thm_WeilConjectures_PoincareDuality_TraceFK_res_freeTerminal_coefficient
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
# Solution of `WeilConjectures.PoincareDuality.TraceFK.HFinite_restriction_square`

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

theorem res_freeTerminal_unit {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) (y : SmallEtaleCohomology X F q) :
    GabberAffine.res f F q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) F q y) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) ((smallEtalePullback f).obj F) q
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).unit.app F) q y) := by
  have h := res_freeTerminal_coefficient f F ((smallEtalePullback f).obj F) (𝟙 _) q y
  rw [Ext.comp_mk₀_id, Adjunction.homEquiv_id] at h
  exact h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

/-- The finite-morphism isomorphism in cohomology commutes with restriction along a cartesian square -/
theorem _root_.solution
    {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
    [IsFinite f] [IsFinite f'] (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (y : SmallEtaleCohomology X ((smallEtalePushforward f).obj G) q) :
    pullbackCoeff g' ((smallEtalePullbackPushforwardAdjunction g').unit.app G) q
      (HFiniteEquiv f G q y) =
    HFiniteEquiv f' ((smallEtalePullback g').obj G) q
      (pullbackCoeff g
        ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _ ((bcMap h).app G))
        q y) := by
  let eX := freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)
  let eY' := freeSheafTerminalIso (smallEtaleSiteTopology Y') (termIsTerminal Y')
  have hr := HigherDirectImage.Res.res_hfin h G q
    (extPrecompIso eX ((smallEtalePushforward f).obj G) q y)
  rw [hfin_freeTerminal_HFinite, res_freeTerminal_unit,
    res_freeTerminal_coefficient] at hr
  simp only [Functor.comp_obj] at hr
  rw [hfin_freeTerminal_HFinite] at hr
  exact (extPrecompIso eY' ((smallEtalePullback g').obj G) q).injective hr

end WeilConjectures.PoincareDuality.TraceFK
end

end
