-- Prove2me | Theorems.hex_0f.hex_e1.Thm_CVQKD_Purification_eveBra_eveUnitary
-- name    : CVQKD.Purification.eveBra_eveUnitary
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:02.195963+00:00
-- url     : https://prove2.me/theorems/0fe148eb-d9b1-5617-bc15-b14823853172
-- title:
--   eve Bra eve Unitary (Purification.PureMarginals)
-- statement:
--   In the `CVQKD.Purification.PureMarginals` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.eveBra_eveUnitary`) establishes the formalized property **eve Bra eve Unitary** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   Module context: Full countable pure-state marginals and their exact optical resolution. All occupation indices are retained. The marginal is constructed by the existing positive density integral in ambient bounded operators.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 10 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.eveBra_eveUnitary` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.eveBra_eveUnitary (V : Space M ≃ₗᵢ[ℂ] Space M) (x : Space M) (ψ : EveSpace (Occupation M) E) : eveBra x (eveUnitary V ψ) = eveBra (V.symm x) ψ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PureMarginals.lean#L135-L145

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase

noncomputable section
/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals
omit [Fintype M] [DecidableEq M] [SeparableSpace E]

theorem CVQKD.Purification.eveBra_eveUnitary (V : Space M ≃ₗᵢ[ℂ] Space M)
    (x : Space M) (ψ : EveSpace (Occupation M) E) :
    eveBra x (eveUnitary V ψ) = eveBra (V.symm x) ψ := by sorry
