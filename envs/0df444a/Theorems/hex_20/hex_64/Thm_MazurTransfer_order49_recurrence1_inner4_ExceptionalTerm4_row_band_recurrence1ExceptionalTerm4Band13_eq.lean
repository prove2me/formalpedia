-- Prove2me | Theorems.hex_20.hex_64.Thm_MazurTransfer_order49_recurrence1_inner4_ExceptionalTerm4_row_band_recurrence1ExceptionalTerm4Band13_eq
-- name    : MazurTransfer.order49_recurrence1_inner4_ExceptionalTerm4_row_band_recurrence1ExceptionalTerm4Band13_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T10:15:06.792025+00:00
-- url     : https://prove2.me/theorems/2064f366-975e-4806-93e8-54282c377d13
-- title:
--   First recurrence ExceptionalTerm4: recurrence1ExceptionalTerm4Band13 eq
-- statement:
--   Let $U_i,V_i\in\mathbb{Q}[t]$ be the two original row or band polynomials specified in the formal statement for ExceptionalTerm4 in the first order-49 pseudo-division recurrence. Establish the unconditional identity
--   \[U_i=V_i.\]
--   This identity supplies one exact original row or band in the product certificate and preserves every original coefficient.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence1ExceptionalTerm4.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm4Band13_eq. The original normalized identity timed out after300s; its original row and band kernel dependencies now select smaller closed proof contracts. Exact complete original Lean AST signature and proof-command ranges are retained, with checked resolved-reference changes only. Newly exported pure helper values are independently kernel-reflexivity compared against actual original constants. No proof is included in that data package. Apache-2.0 attribution is preserved. Named downstream consumers: normalized coefficient 4 exact certificate, first-recurrence certificate, bounded-resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_0d.hex_9c.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart0
import Definitions.hex_7e.hex_b9.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart1
import Definitions.hex_ff.hex_fd.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart2
import Definitions.hex_b6.hex_89.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart3
import Definitions.hex_3e.hex_60.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart4
import Definitions.hex_2d.hex_67.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart5
import Definitions.hex_13.hex_d7.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart6
import Definitions.hex_03.hex_9c.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart7
import Definitions.hex_9c.hex_b6.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm4ExactRowBandDataPart8
import Definitions.hex_8e.hex_39.Def_MazurTransfer_Order49Recurrence1Inner4ExactHelperDataPart3
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner4_ExceptionalTerm4_row_band_recurrence1ExceptionalTerm4Band13_eq :
    MazurTransfer.Order49Recurrence1ExceptionalTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm4Band13 = MazurTransfer.Order49Recurrence1Inner4ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm4Block13 := by sorry
