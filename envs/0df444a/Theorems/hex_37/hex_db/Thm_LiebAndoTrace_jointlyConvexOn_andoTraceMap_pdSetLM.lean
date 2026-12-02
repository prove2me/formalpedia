-- Prove2me | Theorems.hex_37.hex_db.Thm_LiebAndoTrace_jointlyConvexOn_andoTraceMap_pdSetLM
-- name    : LiebAndoTrace.jointlyConvexOn_andoTraceMap_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:55:29.865546+00:00
-- url     : https://prove2.me/theorems/37db66bb-2f83-52bd-8e6b-acb1ea383697
-- title:
--   Lieb Ando Trace: jointly Convex On ando Trace Map pd Set LM
-- statement:
--   Joint convexity on the positive-definite cone for `1 ≤ q ≤ 2`, `0 ≤ r ≤ 1`,
--   and `1 ≤ q - r` of the real part of `Tr (A ^ q * star K * B ^ (-r) * K)`,
--   for fixed `K : L ℋ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean#L147-L226
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsCore.lean#L147-L226

import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean SandwichedRenyiRelativeEntropy
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
variable [Nontrivial ℋ]

theorem LiebAndoTrace.jointlyConvexOn_andoTraceMap_pdSetLM
    {q r : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hqr : 1 ≤ q - r) (K : L ℋ) :
    JointlyConvexOn pdSetLM pdSetLM (andoTraceMap q r K) := by sorry
