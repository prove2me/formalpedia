-- Prove2me | Theorems.hex_3f.hex_c7.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_pLoc
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_pLoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:02.723699+00:00
-- url     : https://prove2.me/theorems/3fc7d92e-adb2-515d-a438-d717503359b5
-- title:
--   Compactly supported higher direct images of an elementary fibration, étale locally
-- statement:
--   Let $K$ be perfect, $D$ an elementary fibration over a $K$-algebra $B$ of finite type, and $\tau:T\to\operatorname{Spec}B$ étale, separated and quasi-compact with $T$ reduced. There is a natural map $\tau_!\circ R^q(f_T)_*\to R^qf_*\circ\tau'_!$ which is an isomorphism on torsion sheaves.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.PoincareDuality.FundSucc.exists_pLoc (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B) {T : Scheme.{0}} [IsReduced T]
    (τ : T ⟶ Spec (.of B)) [Etale τ] [IsSeparated τ] [QuasiCompact τ] (q : ℕ) :
    ∃ c : higherDirectImage (pullback.snd D.f τ) q ⋙ shriek τ ⟶
        shriek (pullback.fst D.f τ) ⋙ higherDirectImage D.f q,
      ∀ H, HenselPair.IsTorsionSheaf H → IsIso (c.app H) := by sorry
