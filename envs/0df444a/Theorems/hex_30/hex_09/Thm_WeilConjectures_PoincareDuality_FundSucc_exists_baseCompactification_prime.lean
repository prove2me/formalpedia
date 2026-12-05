-- Prove2me | Theorems.hex_30.hex_09.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_baseCompactification_prime
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_baseCompactification_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:27.76637+00:00
-- url     : https://prove2.me/theorems/3009cf27-5179-5528-8977-7e6c776347d5
-- title:
--   Compactifying the base of an elementary fibration
-- statement:
--   For $\operatorname{Spec}B$ smooth of dimension $d$ over $K$, there is a proper locally projective $S_b$ over $K$ with a closed $Z_s$ whose complement is isomorphic to $\operatorname{Spec}B$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial FiniteFields.Betti
open WeilConjectures.Etale WeilConjectures.TraceFormula.Additivity
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.PoincareDuality.FundSucc.exists_baseCompactification_prime {K : Type} [Field K] {B : Type} [CommRing B] (d : ℕ)
    (q : Spec (.of B) ⟶ Spec (.of K)) [SmoothOfRelativeDimension d q] :
    ∃ (Sb Zs : Scheme.{0}) (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) (_ : IsClosedImmersion iS)
      (_ : IsProper gS) (_ : LocallyProjective K gS)
      (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) (_ : IsIso eS),
      SmoothOfRelativeDimension d (jCompl iS ≫ gS) ∧ eS ≫ jCompl iS ≫ gS = q := by sorry
