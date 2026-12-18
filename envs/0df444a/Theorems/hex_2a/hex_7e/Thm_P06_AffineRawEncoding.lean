-- Prove2me | Theorems.hex_2a.hex_7e.Thm_P06_AffineRawEncoding
-- name    : P06_AffineRawEncoding
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:13:21.464985+00:00
-- url     : https://prove2.me/theorems/2a7e5f02-9d20-5e6b-a930-04a9f83c4357
-- title:
--   Exact formal-shift degree and affine-interface rank for a nondegenerate raw clause product
-- statement:
--   For a finite raw CNF clause family over F₂, assume (1) every literal polynomial factor is nonzero and (2) every clause polynomial, one plus the product of its literal factors, is nonzero. Under the formal translation xᵢ ↦ xᵢ + vᵢt for a direction v and a formal parameter t, while every auxiliary variable uⱼ is held fixed, the polynomial degree is exactly the number of literal occurrences whose x-coefficient row has nonzero pairing with v; repeated occurrences count separately. Moreover, any factorization through k affine interface literals (with the same auxiliary variables retained) has x-row span rank at most the interface span rank and at most k. A factorization attaining the row-space rank exists with interface coordinates having zero auxiliary-variable coefficients. The claim is conditional on both nonzero assumptions and does not cover degenerate zero-factor or zero-clause cases in general, nor does it resolve the broader P06 problem.
-- source:
--   Local formalization from p06-affine-translation/Definitions/Def_P06AffineRaw.lean and the checked proof in p06-affine-translation/PlatformSolution.lean; this package isolates the raw-clause affine-translation result.

import Definitions.hex_f5.hex_3f.Def_P06AffineRawEncoding
open P06AffineTranslation

theorem P06_AffineRawEncoding {n u m : ℕ} (cs : Fin m → RawClause n u) (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0) (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0) : P06AffineTranslation.P06_AffineRawEncoding cs hfactor houter := by sorry
