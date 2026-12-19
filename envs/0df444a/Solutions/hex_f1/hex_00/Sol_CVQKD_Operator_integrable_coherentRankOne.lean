-- Prove2me | solution 1 for CVQKD.Operator.integrable_coherentRankOne
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:37.141328+00:00
-- url     : https://prove2.me/submissions/e3c35247-7ff1-4c28-b7ea-da6f99aaa8e7

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_c9.hex_53.Thm_CVQKD_Operator_ae_norm_normalizedCoherent
import Theorems.hex_5d.hex_e5.Thm_CVQKD_Operator_aestronglyMeasurable_normalizedCoherent
import Theorems.hex_49.hex_b2.Thm_CVQKD_Operator_isFiniteMeasure_truncatedMeasure
import Mathlib.Data.Finsupp.Encodable

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    Integrable (coherentRankOne n) (truncatedMeasure n η) := by
  let := isFiniteMeasure_truncatedMeasure n hη
  exact integrable_rankOne_of_norm_one (aestronglyMeasurable_normalizedCoherent n hn hη)
    (ae_norm_normalizedCoherent n hn hη)
