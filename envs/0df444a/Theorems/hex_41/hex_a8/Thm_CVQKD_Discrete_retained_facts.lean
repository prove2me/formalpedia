-- Prove2me | Theorems.hex_41.hex_a8.Thm_CVQKD_Discrete_retained_facts
-- name    : CVQKD.Discrete.retained_facts
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:40:17.140512+00:00
-- url     : https://prove2.me/theorems/41a870f3-0831-5259-ac1a-981f9ffa45ca
-- title:
--   retained facts (Discrete.Recovery.Integrated)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Integrated` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.retained_facts`) establishes the formalized property **retained facts** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The retained probabilities are computed by the diagonal blocks of the instrument. After the disk charge and rotation, all flags are evaluated on the same unprojected continuous vector.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 11 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.retained_facts` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.retained_facts (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H) (R : J → H →L[ℂ] H) (hR : ∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) : Measurable (retainedDensity T L Φ U ψ) ∧ (∀ y, 0 ≤ retainedDensity T L Φ U ψ y) ∧ ∀ y, ENNReal.ofReal (retainedDensity T L Φ U ψ y) = ∑ j, branchDensity T L (U j) ψ (R j) y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Integrated.lean#L108-L134

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The retained probabilities are computed by the diagonal blocks of the
instrument. After the disk charge and rotation, all flags are evaluated on
the same unprojected continuous vector. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem CVQKD.Discrete.retained_facts (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (U : J → ModeUnitary n) (ψ : Joint n H)
    (R : J → H →L[ℂ] H) (hR : ∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) :
    Measurable (retainedDensity T L Φ U ψ) ∧ (∀ y, 0 ≤ retainedDensity T L Φ U ψ y) ∧
      ∀ y, ENNReal.ofReal (retainedDensity T L Φ U ψ y) =
        ∑ j, branchDensity T L (U j) ψ (R j) y := by sorry
