-- Prove2me | Theorems.hex_14.hex_d3.Thm_CVQKD_Discrete_unitColumn_overlap
-- name    : CVQKD.Discrete.unitColumn_overlap
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:50.470979+00:00
-- url     : https://prove2.me/theorems/14d33af8-75b3-554c-9f7c-8b146d973a94
-- title:
--   unit Column overlap (Discrete.Covariance.Columns)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Columns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.unitColumn_overlap`) establishes the formalized property **unit Column overlap** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.unitColumn_overlap` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.unitColumn_overlap (p : I → ℝ) (v : I → H) (i : {i : I // 0 < p i}) (q : J → ℝ) (w : J → H) (j : {j : J // 0 < q j}) : q j.val * ‖inner ℂ (unitColumn q w j) (unitColumn p v i)‖^2 = ‖inner ℂ (w j.val) (v i.val)‖^2 / p i.val`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Columns.lean#L69-L79

import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
omit [CompleteSpace H]

theorem CVQKD.Discrete.unitColumn_overlap (p : I → ℝ) (v : I → H) (i : {i : I // 0 < p i})
    (q : J → ℝ) (w : J → H) (j : {j : J // 0 < q j}) :
    q j.val * ‖inner ℂ (unitColumn q w j) (unitColumn p v i)‖^2 =
      ‖inner ℂ (w j.val) (v i.val)‖^2 / p i.val := by sorry
