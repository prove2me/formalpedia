-- Prove2me | Theorems.hex_0e.hex_80.Thm_GlobalTheory_CompanionTheory_GaugeSpan_norm_le_one_of_mem
-- name    : GlobalTheory.CompanionTheory.GaugeSpan.norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.93186+00:00
-- url     : https://prove2.me/theorems/0e802872-3500-5cc4-a44e-bcd99bc0c7b4
-- title:
--   Gauge Span: norm le one of mem
-- statement:
--   The Gauge Span construction uses the norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L16-L18

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Automorphic_Reduction_norm_le_one_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP

theorem GlobalTheory.CompanionTheory.GaugeSpan.norm_le_one_of_mem {v : Pl} {x : Qv v} (h : x ∈ v.adicCompletionIntegers ℚ) : ‖x‖ ≤ 1 := by sorry
