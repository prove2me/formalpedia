-- Prove2me | Theorems.hex_1a.hex_db.Thm_P06_CircuitHomogeneousTruncation
-- name    : P06_CircuitHomogeneousTruncation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:49:44.07152+00:00
-- url     : https://prove2.me/theorems/1adbcea2-5149-5ad9-9982-7c68c248a2e2
-- title:
--   Recursive arithmetic-circuit layers detect the polynomial degree bound
-- statement:
--   For a finite topologically ordered arithmetic DAG over F₂, recursively form the homogeneous layers through degree d: constants and inputs contribute to their natural degrees, sums are computed componentwise, and product layers use convolution. At any output, each layer k ≤ d is exactly the degree-k homogeneous component of the ordinary polynomial computed by the original circuit. Therefore the original output minus the sum of those layers is the zero polynomial if and only if the original polynomial has total degree at most d. This theorem concerns polynomial semantics of the recurrence; it does not formalize an output-circuit encoding, bit complexity, or a polynomial-time reduction.
-- source:
--   P06 research archive, degree auditing and polynomial identity testing; homogeneous truncation semantic component; no originality claim.

import Definitions.hex_56.hex_9e.Def_P06_CircuitTruncationModel

theorem P06_CircuitHomogeneousTruncation {s : ℕ} (d : ℕ)
    (c : PitAuditCircuit.Circuit s) (out : Fin s) :
    (∀ k ≤ d,
      PitAuditCircuit.layerAt d c out.val out.isLt k =
        MvPolynomial.homogeneousComponent k (PitAuditCircuit.evalAt c out.val out.isLt)) ∧
    (PitAuditCircuit.evalAt c out.val out.isLt - PitAuditCircuit.layersThrough d c out = 0 ↔
      (PitAuditCircuit.evalAt c out.val out.isLt).totalDegree ≤ d) := by sorry
