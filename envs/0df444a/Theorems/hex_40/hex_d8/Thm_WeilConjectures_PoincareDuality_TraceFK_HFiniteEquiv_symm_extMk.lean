-- Prove2me | Theorems.hex_40.hex_d8.Thm_WeilConjectures_PoincareDuality_TraceFK_HFiniteEquiv_symm_extMk
-- name    : WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_extMk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:51.228102+00:00
-- url     : https://prove2.me/theorems/40d86b87-aeb3-543c-8879-207b2052bad5
-- title:
--   Cohomology along a finite map, on cocycles
-- statement:
--   For finite $p$, the identification $H^n(P,F)\cong H^n(Q,p_*F)$ sends the class of a cocycle of an injective resolution to the class of its pushforward.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_81.hex_bb.Def_WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution)

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardFiniteHFiniteCocycleReadback

theorem WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_extMk
    {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F)
    {n : ℕ} (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X n)
    (m : ℕ) (hm : n + 1 = m) (hc : c ≫ R.cocomplex.d n m = 0) :
    let Pp := smallEtalePushforward p
    let J := exactMappedInjectiveResolution Pp R
    let cQ := betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
    let hcQ : cQ ≫ J.cocomplex.d n m = 0 := by
      change (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
        Pp.map (R.cocomplex.d n m) = 0
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
        Functor.map_zero, comp_zero]
    (HFiniteEquiv p F n).symm (R.extMk c m hm hc) = J.extMk cQ m hm hcQ := by sorry
