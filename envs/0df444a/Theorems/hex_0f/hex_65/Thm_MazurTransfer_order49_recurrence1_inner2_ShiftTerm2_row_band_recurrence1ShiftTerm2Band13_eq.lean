-- Prove2me | Theorems.hex_0f.hex_65.Thm_MazurTransfer_order49_recurrence1_inner2_ShiftTerm2_row_band_recurrence1ShiftTerm2Band13_eq
-- name    : MazurTransfer.order49_recurrence1_inner2_ShiftTerm2_row_band_recurrence1ShiftTerm2Band13_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T10:16:17.582499+00:00
-- url     : https://prove2.me/theorems/0f653f53-86ae-41a2-9167-857faee1e408
-- title:
--   First recurrence ShiftTerm2: recurrence1ShiftTerm2Band13 eq
-- statement:
--   Let $U_i,V_i\in\mathbb{Q}[t]$ be the two original row or band polynomials specified in the formal statement for ShiftTerm2 in the first order-49 pseudo-division recurrence. Establish the unconditional identity
--   \[U_i=V_i.\]
--   This identity supplies one exact original row or band in the product certificate and preserves every original coefficient.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence1ShiftTerm2.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Band13_eq. The original normalized identity timed out after300s; its original row and band kernel dependencies now select smaller closed proof contracts. Exact complete original Lean AST signature and proof-command ranges are retained, with checked resolved-reference changes only. Newly exported pure helper values are independently kernel-reflexivity compared against actual original constants. No proof is included in that data package. Apache-2.0 attribution is preserved. Named downstream consumers: normalized coefficient 2 exact certificate, first-recurrence certificate, bounded-resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_c1.hex_3a.Def_MazurTransfer_Order49Recurrence1Inner2ExactHelperDataPart1
import Definitions.hex_d1.hex_1a.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart0
import Definitions.hex_17.hex_f4.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart1
import Definitions.hex_2a.hex_6e.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart10
import Definitions.hex_8e.hex_65.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart11
import Definitions.hex_33.hex_f6.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart2
import Definitions.hex_4b.hex_58.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart3
import Definitions.hex_85.hex_37.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart4
import Definitions.hex_8a.hex_a4.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart5
import Definitions.hex_25.hex_c4.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart6
import Definitions.hex_ac.hex_7b.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart7
import Definitions.hex_a6.hex_06.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart8
import Definitions.hex_5b.hex_41.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart9
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner2_ShiftTerm2_row_band_recurrence1ShiftTerm2Band13_eq :
    MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Band13 = MazurTransfer.Order49Recurrence1Inner2ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Block13 := by sorry
