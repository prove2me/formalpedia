-- Prove2me | Theorems.hex_18.hex_e7.Thm_GlobalTheory_CompanionTheory_SW_FstarPer_continuous_qf
-- name    : GlobalTheory.CompanionTheory.SW.FstarPer.continuous_qf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:35:36.731065+00:00
-- url     : https://prove2.me/theorems/18e7e77a-0769-5db8-a9b3-a4952efcdef9
-- title:
--   Fstar Per: continuous qf
-- statement:
--   The Fstar Per construction uses the continuous qf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilOperatorIntegralInvariance.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilOperatorIntegralInvariance.lean#L17-L20

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_3c.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FstarPer

theorem GlobalTheory.CompanionTheory.SW.FstarPer.continuous_qf {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (h : A F) (B : Matrix ι ι (A F)) : Continuous (qf h B) := by sorry
