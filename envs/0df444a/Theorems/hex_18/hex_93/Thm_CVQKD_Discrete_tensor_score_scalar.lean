-- Prove2me | Theorems.hex_18.hex_93.Thm_CVQKD_Discrete_tensor_score_scalar
-- name    : CVQKD.Discrete.tensor_score_scalar
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:41.004477+00:00
-- url     : https://prove2.me/theorems/1893115a-84a3-52bc-8019-6c5b66143a7c
-- title:
--   tensor score scalar (Discrete.Recovery.TensorScore)
-- statement:
--   In the `CVQKD.Discrete.Recovery.TensorScore` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tensor_score_scalar`) establishes the formalized property **tensor score scalar** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Tensorisation on the full countable occupation space. The cost of the test is evaluated at the original Bob record, before any change of variables.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 9, importing 6 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tensor_score_scalar` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tensor_score_scalar {m n : ℕ} {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Fin n → ℂ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i) (v : TupleSpace n) : ∑ r, samplePrice s h a q y r * mass (inner ℂ (tupleSample L r) v) ≤ (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x, fieldPrice s...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/TensorScore.lean#L134-L179

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Tensorisation on the full countable occupation space. The cost of the
test is evaluated at the original Bob record, before any change of variables. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.tensor_score_scalar {m n : ℕ} {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Fin n → ℂ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (v : TupleSpace n) :
    ∑ r, samplePrice s h a q y r * mass (inner ℂ (tupleSample L r) v) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x, fieldPrice s h a y x *
        mass (inner ℂ (tupleCoherent x) v) := by sorry
