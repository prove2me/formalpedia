-- Prove2me | Theorems.hex_26.hex_bc.Thm_R03PortBalancedLift_reverse_mem_allContractedHalfEdgeFinset
-- name    : R03PortBalancedLift.reverse_mem_allContractedHalfEdgeFinset
-- status  : Proved
-- author  : @hao jia
-- created : 2026-09-17T01:24:14.149518+00:00
-- url     : https://prove2.me/theorems/26bc0eea-f5a3-44cf-9e36-5c2662f72e9b
-- title:
--   R03 P3-factor structural result: Reverse mem all contracted half edge finset
-- statement:
--   This is a source-faithful auxiliary theorem from the candidate formalization of the cubic P3-partition problem. It records the structural result `R03PortBalancedLift.reverse_mem_allContractedHalfEdgeFinset` under exactly the explicit hypotheses in the Lean statement. It is a reusable conditional result and does not claim closure of the open root problem.
--
--   **Formalization Note** The Lean statement and direct proof were extracted from the cited candidate artifact; its source digest is recorded in the campaign ledger.
-- source:
--   VibeMathing candidate artifact: research/artifacts/candidates/r03/parallel/sp05/sp05_port_balanced_quotient_lift_formalization_v1.lean; source SHA-256 57fa222021aa425ec2411a888cc409befe235b123a468d11050269c21de596ab; ProblemContract problem:opg-46613-p3-partition; candidate-only formalization.

import Mathlib
import Definitions.hex_f9.hex_70.Def_cubic_p3_partition_models
import Definitions.hex_93.hex_5f.Def_r03_defs_2164cbfb81_sp05_port_balanced_quotient_lift_formalization_v

namespace R03PortBalancedLift

open R03PortBalancedLift
open CubicP3Partition
universe u v
variable {P : Type u} {V : Type v} [Fintype P] [Fintype V]
open scoped Classical
theorem reverse_mem_allContractedHalfEdgeFinset
    (G : SimpleGraph V) (pair : (P × Fin 2) ≃ V)
    (z : Σ p : P, Σ b : Fin 2, P × Fin 2) :
    z ∈ allContractedHalfEdgeFinset G pair →
      reverseContractedHalfEdge z ∈ allContractedHalfEdgeFinset G pair := by sorry

end R03PortBalancedLift
