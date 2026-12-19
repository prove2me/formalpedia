-- Prove2me | Theorems.hex_35.hex_6e.Thm_CVQKD_Discrete_combined_raised
-- name    : CVQKD.Discrete.combined_raised
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:06.961951+00:00
-- url     : https://prove2.me/theorems/356e1186-a4c1-5606-9153-2a10fc620bc7
-- title:
--   combined raised (Discrete.Correction.Slope)
-- statement:
--   In the `CVQKD.Discrete.Correction.Slope` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.combined_raised`) establishes the formalized property **combined raised** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.combined_raised` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.combined_raised {a b u c x : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) (hu : 0 ≤ u) (hx : 0 < x) (hx' : x < 1) (hc : 0 ≤ c) (hca : SlopeTest a x c) (hcb : SlopeTest b x c) : a * modeGap a b u + a*c*(1-a*b*u) ≤ raisedFirst a x + a^2*u*raisedSecond b x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Slope.lean#L41-L50

import Definitions.hex_46.hex_f1.Def_CVQKD_Discrete_Correction_Residual
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem CVQKD.Discrete.combined_raised {a b u c x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hu : 0 ≤ u) (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest a x c) (hcb : SlopeTest b x c) :
    a * modeGap a b u + a*c*(1-a*b*u) ≤ raisedFirst a x + a^2*u*raisedSecond b x := by sorry
