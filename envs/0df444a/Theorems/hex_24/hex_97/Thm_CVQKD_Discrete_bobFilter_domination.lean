-- Prove2me | Theorems.hex_24.hex_97.Thm_CVQKD_Discrete_bobFilter_domination
-- name    : CVQKD.Discrete.bobFilter_domination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:41.701686+00:00
-- url     : https://prove2.me/theorems/249796df-6a4b-549d-a2f9-7069b4732e1d
-- title:
--   bob Filter domination (Discrete.Gaussian.Input)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Input` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bobFilter_domination`) establishes the formalized property **bob Filter domination** within the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 9 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bobFilter_domination` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bobFilter_domination (y : Outcome n) : (bobFilter hn hΛ hR y) ∘L adjoint (bobFilter hn hΛ hR y) ≤ (R/4) • operator (eveMarginal n Λ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Input.lean#L71-L76

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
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
variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
variable (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hn hΛ hR

theorem CVQKD.Discrete.bobFilter_domination (y : Outcome n) :
    (bobFilter hn hΛ hR y) ∘L adjoint (bobFilter hn hΛ hR y) ≤
      (R/4) • operator (eveMarginal n Λ) := by sorry
