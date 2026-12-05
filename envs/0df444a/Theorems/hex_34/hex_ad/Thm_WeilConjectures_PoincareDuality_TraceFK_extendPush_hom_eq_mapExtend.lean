-- Prove2me | Theorems.hex_34.hex_ad.Thm_WeilConjectures_PoincareDuality_TraceFK_extendPush_hom_eq_mapExtend
-- name    : WeilConjectures.PoincareDuality.TraceFK.extendPush_hom_eq_mapExtend
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:09:48.828682+00:00
-- url     : https://prove2.me/theorems/34adc50d-6252-5110-a1e6-69b99902de4d
-- title:
--   Two descriptions of the extended image agree
-- statement:
--   `extendPushNatIso` agrees with the identification `mapExtendIso` of Mathlib.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_be.hex_66.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExtendPushNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex

open WeilConjectures.CurveTrace (mapExtendIso)

theorem WeilConjectures.PoincareDuality.TraceFK.extendPush_hom_eq_mapExtend
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (T : A ⥤ B) [T.Additive] (K : CochainComplex A ℕ) :
    ((extendPushNatIso T).app K).hom = (mapExtendIso T K).hom := by sorry
