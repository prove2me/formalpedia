-- Prove2me | Theorems.hex_42.hex_91.Thm_CVQKD_Discrete_high_energy_form
-- name    : CVQKD.Discrete.high_energy_form
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:06.568463+00:00
-- url     : https://prove2.me/theorems/42916ae2-3beb-5a22-947a-b68d454625de
-- title:
--   high energy form (Discrete.Protocol.Attenuation)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Attenuation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.high_energy_form`) establishes the formalized property **high energy form** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Energy tilt on an arbitrary joint vector, diagonal in the physical photon number.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 11 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.high_energy_form` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.high_energy_form (hs : 0 ≤ s) (K : ℕ) (ψ : Joint n E) : twoModeForm s 1 0 ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ) ≤ ((1+s) ^ (2*n+K+1))⁻¹ * ‖ψ‖^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Attenuation.lean#L106-L118

import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section
/-! Energy tilt on an arbitrary joint vector, diagonal in the physical photon number. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ}
open CVQKD.Energy CVQKD.Invariant CVQKD.Parallel.SourceReplacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {s r : ℝ}

theorem CVQKD.Discrete.high_energy_form (hs : 0 ≤ s) (K : ℕ) (ψ : Joint n E) :
    twoModeForm s 1 0 ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ) ≤
      ((1+s) ^ (2*n+K+1))⁻¹ * ‖ψ‖^2 := by sorry
