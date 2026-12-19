-- Prove2me | Theorems.hex_01.hex_d2.Thm_CVQKD_Discrete_canonical_sample_sum
-- name    : CVQKD.Discrete.canonical_sample_sum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:02.260481+00:00
-- url     : https://prove2.me/theorems/01d28e30-7f6d-5c2d-acd7-9e03b2c26b79
-- title:
--   canonical sample sum (Discrete.Recovery.Physical)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Physical` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.canonical_sample_sum`) establishes the formalized property **canonical sample sum** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Specialization to the physical recovery after trace-preserving photon compression. The channel is fixed by the supported input, while the comparison vector can be any vector of the full two-copy space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 13 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.canonical_sample_sum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.canonical_sample_sum (L : Levels m →L[ℂ] Levels m) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive) (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1) (r : Fin n → Fin m) (y : Outcome n) : ∑ j, branchState (recoveryChannel n K ρ e₀) j (sampleVector L ((fixedEnsemble n K).unitary j) (canonicalInput n K ρ) r y) = sampleState L ρ r y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Physical.lean#L38-L48

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Specialization to the physical recovery after trace-preserving photon
compression. The channel is fixed by the supported input, while the
comparison vector can be any vector of the full two-copy space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem CVQKD.Discrete.canonical_sample_sum (L : Levels m →L[ℂ] Levels m) (ρ : TC (Joint n E))
    (hρ : ρ.val.IsPositive) (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (e₀ : E) (he₀ : ‖e₀‖ = 1) (r : Fin n → Fin m) (y : Outcome n) :
    ∑ j, branchState (recoveryChannel n K ρ e₀) j
      (sampleVector L ((fixedEnsemble n K).unitary j) (canonicalInput n K ρ) r y) =
      sampleState L ρ r y := by sorry
