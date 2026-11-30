-- Prove2me | Theorems.hex_36.hex_30.Thm_MazurTransfer_order49_resultant_recurrence6_term1_band_30
-- name    : MazurTransfer.order49_resultant_recurrence6_term1_band_30
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T23:18:20.088055+00:00
-- url     : https://prove2.me/theorems/363037ca-57bb-4fcf-a2fa-3c1fa07976d2
-- title:
--   Order-49 Term1 band identities 30–35
-- statement:
--   Work in the rational polynomial ring $\mathbb Q[D]$ with the fixed original row and band data. For each index $j=30,\ldots,35$, the fixed sum $C_j$ of the product contributions in coefficient band $j$ equals the original output block $t_j$ of $T_1$: $C_j=t_j$. These unconditional finite identities are used to establish the exact original product identity $A_0S_B=T_1$; no product identity or torsion hypothesis is assumed.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original theorem MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1_eq and complete Lean AST signature range retained. Proof assembled from kernel dependencies and complete original AST commands. Custom rational syntax is expanded at AST-owned term ranges, each replacement separately verified by rfl. All original mathematical types, values, coefficients and Apache-2.0 headers retained. Named consumer: normalizedScalarResidual6. Standalone publication boundary: all exact original data values are kernel-compared with namespace-separated rational polynomial definitions. Original proof body selected at complete AST boundaries and wrapped in the same namespace; all resolved statement references retargeted at AST-owned byte positions. No mathematical values, binders, hypotheses or conclusions are weakened. Named consumer: the exact original normalized scalar platform theorem through its checked data equivalence bridge. Genuine split of the 300-second verification failure: exact original theorem commands and signatures retained at complete AST ranges. No hypotheses added. Named downstream consumer: the unchanged Term1 arithmetic target. Publication-import repair: the theorem and proof body are byte-unchanged, but the preamble imports only its corresponding original row/band partition, with the partition carrying its exact checked transitive arithmetic data. The unrelated remaining partitions and aggregate sums are excluded. Whole proof header replacement uses a Lean parser-owned header range. The prior failed publication handle is retained and never retried unchanged.

import Definitions.hex_b7.hex_14.Def_MazurTransfer_Order49Recurrence6StandaloneTerm1Partition11
open Polynomial
open MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate

theorem MazurTransfer.order49_resultant_recurrence6_term1_band_30 :
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6Term1Band30 = MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1Block30) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6Term1Band31 = MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1Block31) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6Term1Band32 = MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1Block32) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6Term1Band33 = MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1Block33) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6Term1Band34 = MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1Block34) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6Term1Band35 = MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.normalizedResidual6Term1Block35) := by sorry
