-- Prove2me | Theorems.hex_45.hex_c0.Thm_MazurTransfer_order49_recurrence5_exact_integer_field_5
-- name    : MazurTransfer.order49_recurrence5_exact_integer_field_5
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T12:15:40.058878+00:00
-- url     : https://prove2.me/theorems/45c0d6cd-04e5-4711-9c4b-c7230049e6d7
-- title:
--   Fifth recurrence: exact arithmetic identity 5
-- statement:
--   Prove identity 5 from the complete eleven-identity fifth-recurrence integer certificate. The exact registered parent field type is unchanged and independently kernel compared with this statement. This is a mandatory unconditional identity, represented by the same proof-free generic equality certificate.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c, Apache-2.0. Exact field of registered parent MazurTransfer.order49_recurrence5_dense_integer_certificates_and_anchors, target 495a02ae-8bc1-434c-badb-357a6efb2d5a. The complete parent verification hit 300 seconds, so the actual typed conjunction fields are now independently proved. The field is extracted from the actual compiled declaration type and kernel-reflexivity compared with this copied statement; no text-based mathematical cuts are used. Named downstream consumers: the same full eleven-identity parent and unchanged original recurrence5 scalar statements.

import Definitions.hex_33.hex_a5.Def_MazurTransfer_Order49Recurrence5DenseIntegerChunkDataPart1
import Definitions.hex_26.hex_f6.Def_MazurTransfer_Order49Recurrence3IntegerArithmetic
import Definitions.hex_15.hex_8f.Def_MazurTransfer_Order49Recurrence3StandaloneDenseData3
import Definitions.hex_ea.hex_8a.Def_MazurTransfer_Order49ResultantRecurrenceData5
import Definitions.hex_65.hex_32.Def_MazurTransfer_ExactEqualityCertificate
open Polynomial

theorem MazurTransfer.order49_recurrence5_exact_integer_field_5 : @MazurTransfer.ExactEqualityCertificate (List Int)
  (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scale
    MazurTransfer.Order49Recurrence5DenseCandidate.denominator
    (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.mul
      MazurTransfer.Order49Recurrence5DenseCandidate.leadingSquare MazurTransfer.Order49Recurrence5DenseCandidate.a1))
  (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.add
    (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.add
      (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scale
        MazurTransfer.Order49Recurrence5DenseCandidate.denominator
        (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.mul
          MazurTransfer.Order49Recurrence5DenseCandidate.b0
          (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.mul
            MazurTransfer.Order49Recurrence5DenseCandidate.b2 MazurTransfer.Order49Recurrence5DenseCandidate.a3)))
      (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scale
        MazurTransfer.Order49Recurrence5DenseCandidate.denominator
        (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.mul
          MazurTransfer.Order49Recurrence5DenseCandidate.b1
          MazurTransfer.Order49Recurrence5DenseCandidate.quotientConstant)))
    (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.mul
      MazurTransfer.Order49Recurrence5DenseCandidate.exceptionalProductNumerator
      MazurTransfer.Order49Recurrence5DenseCandidate.c1)) := by sorry
