-- Prove2me | Theorems.hex_1e.hex_8b.Thm_ColomboGeneralK2_pfCross_weighted_pullback
-- name    : ColomboGeneralK2.pfCross_weighted_pullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:46.485656+00:00
-- url     : https://prove2.me/theorems/1e8bcf23-64ae-568b-a071-ce6874bd2d04
-- title:
--   Colombo General K2: pf Cross weighted pullback
-- statement:
--   The Colombo General K2 construction uses the pf Cross weighted pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L195-L203
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L195-L203

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}

theorem ColomboGeneralK2.pfCross_weighted_pullback (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (t : I) (ts : List I) :
    pfCross (weightedPairMatrix Z w t) (pullbackList Z w ts) =
      (ts.map fun u ↦ w t * w u * pairMinor Z t u).sum := by sorry
