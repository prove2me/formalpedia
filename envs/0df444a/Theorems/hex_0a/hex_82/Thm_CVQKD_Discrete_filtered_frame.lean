-- Prove2me | Theorems.hex_0a.hex_82.Thm_CVQKD_Discrete_filtered_frame
-- name    : CVQKD.Discrete.filtered_frame
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:36.256656+00:00
-- url     : https://prove2.me/theorems/0a8267cd-8de4-5bb5-9a7c-01390e9f55be
-- title:
--   filtered frame (Discrete.Gaussian.Sampled)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Sampled` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.filtered_frame`) establishes the formalized property **filtered frame** within the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 10 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.filtered_frame` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.filtered_frame {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) {R : ℝ} (hR : 0 < R) (L : Levels m →L[ℂ] Levels m) (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (y : Outcome n) : let f := fun r => bobFilter hn hΛ hR y (star (U (aliceSample L r))) (∑ r : Words n m, rankOne ℂ (f r) (f r)) ≤ ((‖L‖^2)^n * (R/4)) • operator (eveMarginal n Λ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Sampled.lean#L77-L86

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {I : Type*} [Fintype I]

theorem CVQKD.Discrete.filtered_frame {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (L : Levels m →L[ℂ] Levels m) (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n))
    (y : Outcome n) :
    let f := fun r => bobFilter hn hΛ hR y (star (U (aliceSample L r)))
    (∑ r : Words n m, rankOne ℂ (f r) (f r)) ≤
      ((‖L‖^2)^n * (R/4)) • operator (eveMarginal n Λ) := by sorry
