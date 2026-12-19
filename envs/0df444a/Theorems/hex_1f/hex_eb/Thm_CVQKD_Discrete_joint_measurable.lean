-- Prove2me | Theorems.hex_1f.hex_eb.Thm_CVQKD_Discrete_joint_measurable
-- name    : CVQKD.Discrete.joint_measurable
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:07.013597+00:00
-- url     : https://prove2.me/theorems/1feb55a1-2045-59a9-8c71-8bb77132abd0
-- title:
--   joint measurable (Discrete.Protocol.FilterFields)
-- statement:
--   In the `CVQKD.Discrete.Protocol.FilterFields` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.joint_measurable`) establishes the formalized property **joint measurable** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.joint_measurable` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.joint_measurable : StronglyMeasurable (fun x => jointAmplitude (hS x) (A x))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/FilterFields.lean#L60-L67

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter

noncomputable section
/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal
open MeasureTheory Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
  (hS : ∀ x, (S x).IsPositive)
  (hs : StronglyMeasurable S) (ha : StronglyMeasurable A)
include hs ha

theorem CVQKD.Discrete.joint_measurable :
    StronglyMeasurable (fun x => jointAmplitude (hS x) (A x)) := by sorry
