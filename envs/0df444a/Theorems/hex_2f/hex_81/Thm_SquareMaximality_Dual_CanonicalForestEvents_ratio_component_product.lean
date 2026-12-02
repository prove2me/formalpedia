-- Prove2me | Theorems.hex_2f.hex_81.Thm_SquareMaximality_Dual_CanonicalForestEvents_ratio_component_product
-- name    : SquareMaximality.Dual.CanonicalForestEvents.ratio_component_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:43.645705+00:00
-- url     : https://prove2.me/theorems/2f81f01a-b6c9-5aa1-81a3-acdf386d1744
-- title:
--   Canonical Forest Events: ratio component product
-- statement:
--   Negative correlation gives the componentwise product of deletion ratios.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L67-L81
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L67-L81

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

theorem SquareMaximality.Dual.CanonicalForestEvents.ratio_component_product
    (d : CanonicalForestEvents A R S)
    (hneg : (rectangleDual (R + 1) (S + 1)).ForestBlockNegativeCorrelation) :
    (tau A : ℝ) / (tauRect (R + 1) (S + 1) : ℝ) ≤
      ((tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A) : ℝ) /
        (tauRect (R + 1) (S + 1) : ℝ)) *
      ∏ i, ((tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalInterior R S A i) : ℝ) /
        (tauRect (R + 1) (S + 1) : ℝ)) := by sorry
