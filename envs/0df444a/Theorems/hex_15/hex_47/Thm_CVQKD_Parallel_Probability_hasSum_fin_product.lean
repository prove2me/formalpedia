-- Prove2me | Theorems.hex_15.hex_47.Thm_CVQKD_Parallel_Probability_hasSum_fin_product
-- name    : CVQKD.Parallel.Probability.hasSum_fin_product
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:31.419186+00:00
-- url     : https://prove2.me/theorems/154730ba-290a-5663-88a3-3e5152e529ff
-- title:
--   has Sum fin product (Parallel.Probability.ThermalProduct)
-- statement:
--   In the `CVQKD.Parallel.Probability.ThermalProduct` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Probability.hasSum_fin_product`) establishes the formalized property **has Sum fin product** within the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Probability.hasSum_fin_product` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Probability.hasSum_fin_product (m : ℕ) (α : Fin m → Type*) (f : (i : Fin m) → α i → ℝ) (s : Fin m → ℝ) (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i x, 0 ≤ f i x) : HasSum (fun x : (i : Fin m) → α i => ∏ i, f i (x i)) (∏ i, s i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Probability/ThermalProduct.lean#L13-L29

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Moments.Basic

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators
open CVQKD
open CVQKD.Components

theorem CVQKD.Parallel.Probability.hasSum_fin_product (m : ℕ) (α : Fin m → Type*)
    (f : (i : Fin m) → α i → ℝ) (s : Fin m → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) (hn : ∀ i x, 0 ≤ f i x) :
    HasSum (fun x : (i : Fin m) → α i => ∏ i, f i (x i)) (∏ i, s i) := by sorry
