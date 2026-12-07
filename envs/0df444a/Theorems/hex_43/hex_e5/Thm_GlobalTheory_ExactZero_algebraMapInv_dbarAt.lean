-- Prove2me | Theorems.hex_43.hex_e5.Thm_GlobalTheory_ExactZero_algebraMapInv_dbarAt
-- name    : GlobalTheory.ExactZero.algebraMapInv_dbarAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:09.933427+00:00
-- url     : https://prove2.me/theorems/43e5c98d-edc6-5305-8f88-4afd64de995a
-- title:
--   Exact Zero: algebra Map Inv dbar At
-- statement:
--   The Exact Zero construction uses the algebra Map Inv dbar At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L27-L29

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfExactTypeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CxForm
open GlobalTheory GlobalTheory.ExactZero

theorem GlobalTheory.ExactZero.algebraMapInv_dbarAt {n : ℕ} (u : ReciprocityTheory.L2DbarEstimates.V n → Alt n) (v : ReciprocityTheory.L2DbarEstimates.V n) :
    ExteriorAlgebra.algebraMapInv (dbarAt u v) = 0 := by sorry
