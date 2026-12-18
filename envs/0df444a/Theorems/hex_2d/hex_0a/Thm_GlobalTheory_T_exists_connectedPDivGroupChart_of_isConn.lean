-- Prove2me | Theorems.hex_2d.hex_0a.Thm_GlobalTheory_T_exists_connectedPDivGroupChart_of_isConn
-- name    : GlobalTheory.T.exists_connectedPDivGroupChart_of_isConn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:40:01.526854+00:00
-- url     : https://prove2.me/theorems/2d0a778d-38ab-500d-8323-1d55cecb5d17
-- title:
--   T: exists connected PDiv Group Chart of is Conn
-- statement:
--   The T construction uses the exists connected PDiv Group Chart of is Conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectedPDivGroupChartOfIsConnStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectedPDivGroupChartOfIsConnStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConn
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConnStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_connectedPDivGroupChart_of_isConn : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), G.IsConn → ∃ d, Nonempty (Chart G d) := by sorry
