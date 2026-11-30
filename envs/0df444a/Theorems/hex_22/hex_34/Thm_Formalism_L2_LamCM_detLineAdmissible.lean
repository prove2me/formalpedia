-- Prove2me | Theorems.hex_22.hex_34.Thm_Formalism_L2_LamCM_detLineAdmissible
-- name    : Formalism.L2.LamCM.detLineAdmissible
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:03:35.431054+00:00
-- url     : https://prove2.me/theorems/223428c3-4488-4564-abfe-7ccbba7722d9
-- title:
--   Lam CM: det Line Admissible
-- statement:
--   The Lam CM construction uses the det Line Admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ProdMulLeDetIdeal.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ProdMulLeDetIdeal.lean#L130-L134

import Definitions.hex_7f.hex_06.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementA
import Definitions.hex_d2.hex_3d.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ProdMulLeDetIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LamCM
open NumberField IsDedekindDomain
open scoped nonZeroDivisors ComplexOrder
open A2

theorem Formalism.L2.LamCM.detLineAdmissible : DetGood := by sorry
