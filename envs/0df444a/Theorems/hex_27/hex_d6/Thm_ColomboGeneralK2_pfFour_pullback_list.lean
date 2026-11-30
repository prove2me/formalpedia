-- Prove2me | Theorems.hex_27.hex_d6.Thm_ColomboGeneralK2_pfFour_pullback_list
-- name    : ColomboGeneralK2.pfFour_pullback_list
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:46.620512+00:00
-- url     : https://prove2.me/theorems/27d6fc16-fa22-5a9d-a084-4ee7626d710a
-- title:
--   Colombo General K2: pf Four pullback list
-- statement:
--   The `4 x 2s` anti-diagonal minor-summation identity (`AD-MS`), first in a
--   list-indexed form.  Each two-element set of positions contributes exactly
--   once, through `pairMinorSum`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L210-L218
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L210-L218

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}

theorem ColomboGeneralK2.pfFour_pullback_list (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (ts : List I) :
    pfFour (pullbackList Z w ts) = pairMinorSum Z w ts := by sorry
