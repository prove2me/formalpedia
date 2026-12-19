-- Prove2me | Theorems.hex_41.hex_6e.Thm_CVQKD_Operator_sector_lower_bound_of_omitted_norm_le
-- name    : CVQKD.Operator.sector_lower_bound_of_omitted_norm_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:55.56918+00:00
-- url     : https://prove2.me/theorems/416e8520-fc59-5e66-8043-90bef75d6777
-- title:
--   sector lower bound of omitted norm le (Operator.SectorDefect)
-- statement:
--   In the `CVQKD.Operator.SectorDefect` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.sector_lower_bound_of_omitted_norm_le`) establishes the following result: Cauchy--Schwarz applied to the actual omitted positive mixture converts the omitted sector trace bound into the needed finite-sector quadratic-form bound.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 10, importing 11 definition bundles and 8 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.sector_lower_bound_of_omitted_norm_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.sector_lower_bound_of_omitted_norm_le (n : ℕ) (hn : 4 ≤ n) (k : ℕ) {η e : ℝ} (hη : η < 1) (he : (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n) ≤ e) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) : (1 - e) * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/SectorDefect.lean#L119-L156

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution
open scoped CVQKD.Operator.LocalInst_CVQKD_Operator_SectorDefect

theorem CVQKD.Operator.sector_lower_bound_of_omitted_norm_le (n : ℕ) (hn : 4 ≤ n) (k : ℕ)
    {η e : ℝ} (hη : η < 1)
    (he : (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖ ^ 2 ∂manuscriptMeasure n) ≤ e)
    (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    (1 - e) * ‖u‖ ^ 2 ≤ (inner ℂ u (truncatedOperator n η u)).re := by sorry
