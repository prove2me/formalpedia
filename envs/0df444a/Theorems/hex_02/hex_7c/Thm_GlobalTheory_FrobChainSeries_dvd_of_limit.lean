-- Prove2me | Theorems.hex_02.hex_7c.Thm_GlobalTheory_FrobChainSeries_dvd_of_limit
-- name    : GlobalTheory.FrobChainSeries.dvd_of_limit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:07.846738+00:00
-- url     : https://prove2.me/theorems/027c69ac-92cf-578d-9430-149a3dffb435
-- title:
--   Frob Chain Series: dvd of limit
-- statement:
--   The Frob Chain Series construction uses the dvd of limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L20-L23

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
variable {A R : Type*} [CommRing A] [CommRing R]

theorem GlobalTheory.FrobChainSeries.dvd_of_limit (w L : A) (b : ℕ → A) (hL : ∀ n, L - ∑ i ∈ range n, w ^ i * b i ∈ Ideal.span {w ^ n})
    (M : ℕ) : w ^ M ∣ L - ∑ j ∈ range M, b j * w ^ j := by sorry
