-- Prove2me | Theorems.hex_40.hex_07.Thm_ColomboGeneralK2_pfPivotShear_tail
-- name    : ColomboGeneralK2.pfPivotShear_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:33.517599+00:00
-- url     : https://prove2.me/theorems/4007499a-c569-5a0d-bd18-65cdf5e60a36
-- title:
--   Colombo General K2: pf Pivot Shear tail
-- statement:
--   The Colombo General K2 construction uses the pf Pivot Shear tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean#L284-L291
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean#L284-L291

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000

theorem ColomboGeneralK2.pfPivotShear_tail {n : Nat}
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real)
    (i : Fin (2 * n)) (j : Fin (2 * (n + 1))) :
    pfPivotShear A (pfTailIndex n i) j =
      if j = 0 then A 1 (pfTailIndex n i) / A 0 1
      else if j = 1 then -A 0 (pfTailIndex n i) / A 0 1
      else if pfTailIndex n i = j then 1 else 0 := by sorry
