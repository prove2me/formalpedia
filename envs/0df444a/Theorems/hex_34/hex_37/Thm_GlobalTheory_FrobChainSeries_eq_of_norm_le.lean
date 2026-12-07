-- Prove2me | Theorems.hex_34.hex_37.Thm_GlobalTheory_FrobChainSeries_eq_of_norm_le
-- name    : GlobalTheory.FrobChainSeries.eq_of_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:16.238993+00:00
-- url     : https://prove2.me/theorems/34370838-b746-5725-a074-0f7fa826aa01
-- title:
--   Frob Chain Series: eq of norm le
-- statement:
--   The Frob Chain Series construction uses the eq of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L57-L66

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobChainSeries
open Finset
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.LTTilt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.FrobChainSeries.eq_of_norm_le {x u : ℂ_[l]} {a : ℝ} (ha : a < 1)
    (h : ∀ M : ℕ, ‖x - u‖ ≤ 2 * a ^ M) : x = u := by sorry
