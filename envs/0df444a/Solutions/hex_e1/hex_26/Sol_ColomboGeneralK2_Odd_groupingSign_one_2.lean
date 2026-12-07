-- Prove2me | solution 2 for ColomboGeneralK2.Odd.groupingSign_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:48.866295+00:00
-- url     : https://prove2.me/submissions/e5b940cb-e0ff-4731-b17e-49d50ebfe10d

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
theorem solution : groupingSign 1 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
