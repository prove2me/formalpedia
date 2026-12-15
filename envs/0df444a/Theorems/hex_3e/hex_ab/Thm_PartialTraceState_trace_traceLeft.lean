-- Prove2me | Theorems.hex_3e.hex_ab.Thm_PartialTraceState_trace_traceLeft
-- name    : PartialTraceState.trace_traceLeft
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:46:48.843324+00:00
-- url     : https://prove2.me/theorems/3eabf587-5ad3-5f66-a9a4-688b2285c5cd
-- title:
--   The partial trace over the first register preserves the trace
-- statement:
--   Tracing out the first register preserves the trace: for a finite bipartite operator `M` on
--   `H_A ⊗ H_B`, indexed by `A × B`, the reduced operator `Tr_A M` on `H_B` has the same trace as `M`.
--   In coordinates, `(Tr_A M)_{bb'} = Σ_a M_{(a,b),(a,b')}`, so `tr (Tr_A M) = Σ_b Σ_a M_{(a,b),(a,b)}`,
--   which is the trace of `M` with the two sums interchanged.
-- source:
--   Derived statements, proved here. Library infrastructure for the partial traces of the QAlgorithms definitions: the two partial traces are trace preserving and positive, and the product of the marginals of a state is a state. Submitted as the closure facts needed to substitute the product of the marginals of a thermal state into the Gibbs variational principle (Wolf, Verstraete, Hastings, Cirac, arXiv:0704.3906v2, p.2).

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PartialTraceState

theorem trace_traceLeft {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) :
    (traceLeft M).trace = M.trace := by sorry

end PartialTraceState
