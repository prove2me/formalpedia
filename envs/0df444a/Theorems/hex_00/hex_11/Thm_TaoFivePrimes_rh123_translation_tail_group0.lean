-- Prove2me | Theorems.hex_00.hex_11.Thm_TaoFivePrimes_rh123_translation_tail_group0
-- name    : TaoFivePrimes.rh123_translation_tail_group0
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-27T22:35:42.656268+00:00
-- url     : https://prove2.me/theorems/001152bb-c7b4-44d7-acdf-4bc36c362dc8
-- title:
--   Height-123 tail coefficients 40–44
-- statement:
--   For translated local polynomial degrees $40\le n\le44$, the normalized exact translation coefficient has absolute value at most $10^{-32}$. This is an arithmetic tail certificate for the candidate moment polynomial.
-- source:
--   Exact translation of candidate Mellin moment data for the height-123 xi polynomial. The earlier theta-jet and Mellin framework is due to sometik179 and Gabewhigham; the additional rounded data and translation certificates are new.

import Definitions.hex_d6.hex_7f.Def_TaoFivePrimes_RH320TranslationArithmetic
import Definitions.hex_f9.hex_51.Def_TaoFivePrimes_RH123RoundedCoefficients12

theorem TaoFivePrimes.rh123_translation_tail_group0 : ∀ n : Fin 5,
    (10^32:ℤ)*|RH320TranslationArithmetic.numerator 246 (10^40) (40+n.val)| ≤
      (RH320TranslationArithmetic.denominator:ℤ) := by sorry
