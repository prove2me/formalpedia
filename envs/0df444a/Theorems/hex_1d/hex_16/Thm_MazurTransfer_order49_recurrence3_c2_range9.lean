-- Prove2me | Theorems.hex_1d.hex_16.Thm_MazurTransfer_order49_recurrence3_c2_range9
-- name    : MazurTransfer.order49_recurrence3_c2_range9
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T01:04:31.034417+00:00
-- url     : https://prove2.me/theorems/1d1686df-8e4e-4871-af28-ee3daf17f164
-- title:
--   Order-49 third recurrence: c2_range9
-- statement:
--   Interpret a little-endian integer coefficient list as a polynomial over the rationals. The exact original interpretation contract c2_range9 holds, with every coefficient and any quantified list argument retained. This connects the audited integer data to the original rational polynomial operations or coefficient table in the third pseudo-division recurrence.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c, Apache-2.0 per-file headers and authors retained. Original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence3DenseBridge.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.c2_range9 selected by kernel dependencies and complete original Lean AST source ranges. Integer model definitions have separately checked original-value equivalences. Original rational coefficient definitions reused unchanged. Proof names and resolved references are namespace-separated at AST-owned byte ranges. No proof-limit increases or new mathematical hypotheses. Named downstream consumers: the four exact original recurrence3 scalar identities and full order49 exclusion.

import Definitions.hex_e6.hex_aa.Def_MazurTransfer_Order49Recurrence3IntegerTables
import Definitions.hex_ff.hex_b7.Def_MazurTransfer_Order49Recurrence3StandaloneDenseData0
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
import Definitions.hex_37.hex_f7.Def_MazurTransfer_Order49ResultantRecurrenceData3
import Mathlib.Algebra.Polynomial.Degree.Lemmas
open Polynomial

theorem MazurTransfer.order49_recurrence3_c2_range9 (n : ℕ) (hlo : 144 ≤ n) (hhi : n < 160) :
    ((MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.Data.c2.getD n 0 : ℤ) : ℚ) = MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder5Coefficient2.coeff n := by sorry
