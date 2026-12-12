-- Prove2me | Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
-- name    : SymBoolFunc.eventually_scale_comparison
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.151473+00:00
-- url     : https://prove2.me/theorems/13b573db-cab4-5956-bbe8-8d566d65d52b
-- title:
--   Equation (4.3) (Scale comparison: $M^3R\le n\le4M^3R$, $\Lambda_*\le\Lambda\le6\Lambda_*$)
-- statement:
--   Let $\ell=\log(n+3)$. For a real $\Lambda_*$ and an integer $n$ define the standing scales
--   $$r=\bigl\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\bigr\rceil,\qquad M=\bigl\lfloor\sqrt{n/r}\bigr\rfloor,\qquad R=\frac rM,\qquad \Lambda=\frac R\ell .$$
--   Fix $\Lambda_*\ge1$. Then for all sufficiently large $n$ (depending on $\Lambda_*$):
--   1. $M\ge2$;
--   2. $M^3R\le n\le 4M^3R$;
--   3. $\Lambda_*\le\Lambda\le6\Lambda_*$;
--   4. $r=\Lambda\,\ell\,M$.
--
--   These comparisons between the deficit $r$ and the derived scales $M,R,\Lambda$ are used throughout the proof; in particular they show that choosing $\Lambda_*$ large makes $\Lambda$ large, which is what "for large $\Lambda$" means in Sections 4–10.
--
--   **Formalization Note.** "For all sufficiently large $n$" is the Lean filter quantifier `∀ᶠ n in atTop`. Item 4 holds identically by the definitions (as real numbers, using $M\ne0$).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.1, equation (4.3) and the identity $r=\Lambda\ell M$ stated before it. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/StandingParameters.lean#L86-L188

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters

namespace SymBoolFunc

open Filter

theorem eventually_scale_comparison {Λs : ℝ} (hΛ : 1 ≤ Λs) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ scaleM Λs n ∧
      (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n ∧
      (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ∧
      Λs ≤ scaleLam Λs n ∧ scaleLam Λs n ≤ 6 * Λs ∧
      (deficitScale Λs n : ℝ) = scaleLam Λs n * ellOf n * scaleM Λs n := by sorry

end SymBoolFunc
