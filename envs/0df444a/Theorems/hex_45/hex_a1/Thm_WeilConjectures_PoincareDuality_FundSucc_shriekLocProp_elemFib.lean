-- Prove2me | Theorems.hex_45.hex_a1.Thm_WeilConjectures_PoincareDuality_FundSucc_shriekLocProp_elemFib
-- name    : WeilConjectures.PoincareDuality.FundSucc.shriekLocProp_elemFib
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:13:07.982947+00:00
-- url     : https://prove2.me/theorems/45a1a11c-ccb3-582e-8760-f16555ca4f98
-- title:
--   Elementary fibrations satisfy étale locality
-- statement:
--   For $K$ perfect and an elementary fibration $D$ over $B$ whose étale covers are reduced, `ShriekLocProp D.f` holds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSucc
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.PoincareDuality.FundSucc.shriekLocProp_elemFib (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B)
    (hred : ∀ ⦃T : Scheme.{0}⦄ (τ : T ⟶ Spec (.of B)) [Etale τ], IsReduced T) :
    ShriekLocProp D.f := by sorry
