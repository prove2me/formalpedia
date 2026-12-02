-- Prove2me | Theorems.hex_09.hex_7b.Thm_SquareMaximality_Dual_CanonicalForestEvents_log_component_product
-- name    : SquareMaximality.Dual.CanonicalForestEvents.log_component_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:30:11.317222+00:00
-- url     : https://prove2.me/theorems/097b367c-1d7c-516e-b936-97a4fc0e5ff7
-- title:
--   Canonical Forest Events: log component product
-- statement:
--   Additive logarithmic form used by `CanonicalFactorEstimates`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L106-L122
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L106-L122

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}

theorem SquareMaximality.Dual.CanonicalForestEvents.log_component_product
    (d : CanonicalForestEvents A R S)
    (hconn : (inducedGrid A).Connected)
    (hneg : (rectangleDual (R + 1) (S + 1)).ForestBlockNegativeCorrelation) :
    Real.log (tau A : ℝ) - Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
      (Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ)) +
      ∑ i, (Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalInterior R S A i) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ)) := by sorry
