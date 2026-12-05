-- Prove2me | Theorems.hex_08.hex_a0.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_res_projectiveLine_const_two_sepClosed
-- name    : WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two_sepClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:27.984437+00:00
-- url     : https://prove2.me/theorems/08a04263-bea6-5d51-8026-34dbb8eeb099
-- title:
--   H² of the projective line under separably closed extension
-- statement:
--   For separably closed $K\subset L$ and $m$ invertible in $K$, restriction $H^2(\mathbb P^1_K,\mathbb Z/m)\toH^2(\mathbb P^1_L,\mathbb Z/m)$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine

theorem WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two_sepClosed (K L : Type) [Field K] [Field L]
    [IsSepClosed K] [IsSepClosed L] [Algebra K L] (m : ℕ) [NeZero m] (hm : (m : K) ≠ 0) :
    Function.Bijective (res (P1.bcMap K L) (constZN (P1 K) m) 2) := by sorry
