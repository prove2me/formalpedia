-- Prove2me | Theorems.hex_0b.hex_a6.Thm_GlobalTheory_PSer_untiltFrobeniusLaurentSeries_nsmul_approx
-- name    : GlobalTheory.PSer.untiltFrobeniusLaurentSeries_nsmul_approx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:23:04.585497+00:00
-- url     : https://prove2.me/theorems/0ba6dcea-ea0d-54a9-a4f3-0a4f86f28a7e
-- title:
--   PSer: untilt Frobenius Laurent Series nsmul approx
-- statement:
--   The PSer construction uses the untilt Frobenius Laurent Series nsmul approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesNatCombinationApprox.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesNatCombinationApprox.lean#L25-L44

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltAddEstimateLeStatement
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesRadiusSizeLawsStatement
import Definitions.hex_33.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesAddSubLeStatement
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLawsStatement
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLawsStatement
import Definitions.hex_3f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.untiltFrobeniusLaurentSeries_nsmul_approx (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ) (x : Fl l)
    (hh : 1 ≤ h) (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : ‖sh x‖ ≤ r) (m : ℕ) :
    ‖sh (m • x)‖ ≤ r ∧ ‖lam h j (m • x) - (m : ℂ_[l]) * lam h j x‖ ≤ ‖(l : ℂ_[l])‖ * gam l h j r := by sorry
