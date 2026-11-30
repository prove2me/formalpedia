-- Prove2me | Theorems.hex_23.hex_9d.Thm_P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_continuous_mulVec__a61e0bc80781
-- name    : P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_continuous_mulVec__a61e0bc80781
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:33:15.431163+00:00
-- url     : https://prove2.me/theorems/239dc334-d8a2-5538-8ab6-268ae91b7097
-- title:
--   P2 M Global Theory Companion Theory SW Core Self Dual continuous mul Vec  a61e0bc80781: P2 M Global Theory Companion Theory SW Core Self Dual continuous mul Vec  a61e0bc80781
-- statement:
--   The P2 M Global Theory Companion Theory SW Core Self Dual continuous mul Vec  a61e0bc80781 construction uses the P2 M Global Theory Companion Theory SW Core Self Dual continuous mul Vec  a61e0bc80781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L71-L72

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable {F : Type} [Field F] [NumberField F] {ι : Type}
variable [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_continuous_mulVec__a61e0bc80781 (M : Matrix ι ι (A F)) : Continuous fun y : ι → A F => M *ᵥ y := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«Core».«SelfDual».«continuous_mulVec'» := P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_continuous_mulVec__a61e0bc80781
