-- Prove2me | Theorems.hex_28.hex_dc.Thm_CVQKD_Operator_truncatedOperator_lower_bound_of_sector
-- name    : CVQKD.Operator.truncatedOperator_lower_bound_of_sector
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:29.038134+00:00
-- url     : https://prove2.me/theorems/28dc22c9-8c5e-5e76-8878-5798b5472a54
-- title:
--   truncated Operator lower bound of sector (Operator.BlockAssembly)
-- statement:
--   In the `CVQKD.Operator.BlockAssembly` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.truncatedOperator_lower_bound_of_sector`) establishes the following result: Only the displayed finite-sector estimate remains a premise here. The final endpoint must discharge it using the proved defect trace and radial bound.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 12 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.truncatedOperator_lower_bound_of_sector` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.truncatedOperator_lower_bound_of_sector (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη : η < 1) (a : ℝ) (hlower : ∀ k ≤ K, ∀ u : PhysicalSpace n, u ∈ pairSector n k → a * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re) : a • pairCutoffProjection n K ≤ truncatedOperator n η ∧ ∀ h : PhysicalSpace n, a * ‖pairCutoffProjection n K h‖ ^ 2 ≤ ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂truncatedMe...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/BlockAssembly.lean#L157-L174

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Data.Finsupp.Encodable

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.truncatedOperator_lower_bound_of_sector (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη : η < 1) (a : ℝ)
    (hlower : ∀ k ≤ K, ∀ u : PhysicalSpace n, u ∈ pairSector n k →
      a * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re) :
    a • pairCutoffProjection n K ≤ truncatedOperator n η ∧
    ∀ h : PhysicalSpace n, a * ‖pairCutoffProjection n K h‖ ^ 2 ≤
      ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂truncatedMeasure n η := by sorry
