-- Prove2me | Theorems.hex_30.hex_63.Thm_ColomboGeneralK2_pairMinor_eq_det
-- name    : ColomboGeneralK2.pairMinor_eq_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:32.550056+00:00
-- url     : https://prove2.me/theorems/3063615b-2c8e-488f-a4cb-2d0ef970711e
-- title:
--   Colombo General K2: pair Minor eq det
-- statement:
--   `pairMinor` is the genuine determinant of the selected four columns.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L127-L168
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L127-L168

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}

theorem ColomboGeneralK2.pairMinor_eq_det (Z : I → Fin 4 → Fin 2 → R) (t u : I) :
    pairMinor Z t u = (pairMatrix Z t u).det := by sorry
