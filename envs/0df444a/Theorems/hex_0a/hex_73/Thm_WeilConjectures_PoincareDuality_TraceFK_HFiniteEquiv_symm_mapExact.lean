-- Prove2me | Theorems.hex_0a.hex_73.Thm_WeilConjectures_PoincareDuality_TraceFK_HFiniteEquiv_symm_mapExact
-- name    : WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_mapExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:42:04.212141+00:00
-- url     : https://prove2.me/theorems/0a738e34-ded2-5b89-a843-0b2daae64894
-- title:
--   Cohomology along a finite map, by the exact pushforward
-- statement:
--   For finite $p$, the identification $H^n(P,F)\cong H^n(Q,p_*F)$ is the exact functor $p_*$ on Ext classes followed by the unit $\mathbb Z\to p_*\mathbb Z$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_mapExact
    {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    (F : SmallEtaleAbelianSheaf P) (n : ℕ) (x : F.H n) :
    (HFiniteEquiv p F n).symm x =
      (Ext.mk₀ (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        (x.mapExactFunctor (smallEtalePushforward p)) (zero_add n) := by sorry
