-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.freeTerminal_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:05.537584+00:00
-- url     : https://prove2.me/submissions/1b95c186-74fc-4f58-bcaa-07c3259a9f69

import Mathlib
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Theorems.hex_28.hex_15.Thm_WeilConjectures_HigherDirectImage_Curve_equiv0_mk0_freeTerminal
import Theorems.hex_35.hex_42.Thm_WeilConjectures_PoincareDuality_TraceFK_betaConst_unit_tZ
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
# Solution of `WeilConjectures.PoincareDuality.TraceFK.freeTerminal_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

theorem freeTerminalIso_generator (X : Scheme.{0}) :
    homFreeSheafEquiv (smallEtaleSiteTopology X) (termObj X)
      (const X (AddCommGrpCat.of (ULift.{1} ℤ)))
      (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom =
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1}
      (termIsTerminal X)).unit.app (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1) := by
  have h := WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal
    (const X (AddCommGrpCat.of (ULift.{1} ℤ)))
    (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom
  rw [Iso.inv_hom_id, equiv₀_mk₀, Adjunction.homEquiv_id] at h
  exact h.symm

end WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.GabberAffine

/-- The free sheaf on the terminal object under pullback -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) :
    tau f ≫ (smallEtalePullback f).map
      (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom ≫
      (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom =
    (freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)).hom := by
  apply (homFreeSheafEquiv (smallEtaleSiteTopology Y) (topEtale Y)
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ)))).injective
  change homFreeSheafEquiv _ _ _
    ((freeSheafFunctor _).map (tZ f) ≫
      (((pullbackFreeIso f (topEtale X)).inv ≫ (smallEtalePullback f).map
          (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom) ≫
        (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom)) = _
  rw [homFreeSheafEquiv_naturality, homFreeSheafEquiv_comp,
    homFreeSheafEquiv_inv_map]
  simp only [Functor.id_obj]
  rw [freeTerminalIso_generator, freeTerminalIso_generator]
  have h := betaConst_unit_tZ f
  rw [betaConst, Adjunction.homEquiv_unit] at h
  exact h

end WeilConjectures.PoincareDuality.TraceFK
end

end
