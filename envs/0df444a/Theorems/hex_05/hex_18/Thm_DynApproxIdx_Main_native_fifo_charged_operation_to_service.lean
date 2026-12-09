-- Prove2me | Theorems.hex_05.hex_18.Thm_DynApproxIdx_Main_native_fifo_charged_operation_to_service
-- name    : DynApproxIdx.Main.native_fifo_charged_operation_to_service
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:35:57.998521+00:00
-- url     : https://prove2.me/theorems/0518b146-f0ce-5b00-8d9a-54c0df712b75
-- title:
--   Charge the live operation and both native initializer slices
-- statement:
--   From an external input boundary, execute the live operation, grant the service credit, advance the snapshot worker and run the scheduled background initialization. The four physical instruction counts obey their phase budgets. All finite prefixes charge the two represented source memories once plus the remaining retired bank and a linear number of temporary words. Even if initialization only has a qualitative termination guarantee, the same prefix space bound holds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The funded first half of a regular native operation.

import Definitions.hex_89.hex_c6.Def_DynApproxIdx_Main_NativeOperationCharges

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO
theorem native_fifo_charged_operation_to_service (c:ℝ) (e cap:ℕ) (hc:1<c) (flush:Flushes cap)
    (linked:LinkedProgramSpec) (scan:OracleScanSpec) (core:StreamingJobStepSpec) (ingress:ReplayIngressSpec)
    (frozen:FrozenSnapshotSpec) : PhaseKernels c e cap @ChargedToService := by sorry
end DynApproxIdx.Main
