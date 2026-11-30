-- Prove2me | Theorems.hex_1b.hex_6e.Thm_UpperTheory_Ru_crystallineComparison_splitEx
-- name    : UpperTheory.Ru.crystallineComparison.splitEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:18.313503+00:00
-- url     : https://prove2.me/theorems/1b6ea9bc-6288-5586-b4b3-cc1b7fc32448
-- title:
--   crystalline Comparison: split Ex
-- statement:
--   The crystalline Comparison construction uses the split Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/LiftIntegral.lean#L301-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/LiftIntegral.lean#L301-L377

import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_38.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LiftIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Ru.crystallineComparison.splitEx :
    UpperTheory.Ru.crystallineComparison.SplitEx := by sorry
