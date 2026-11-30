-- Prove2me | Theorems.hex_3f.hex_c4.Thm_P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_norm_inv__ba43290bbb15
-- name    : P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_norm_inv__ba43290bbb15
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:46.370783+00:00
-- url     : https://prove2.me/theorems/3fc46208-18b9-52ce-bd43-8e589ce3900b
-- title:
--   P2 M Global Theory Companion Theory SW Core Self Dual norm inv  ba43290bbb15: P2 M Global Theory Companion Theory SW Core Self Dual norm inv  ba43290bbb15
-- statement:
--   The P2 M Global Theory Companion Theory SW Core Self Dual norm inv  ba43290bbb15 construction uses the P2 M Global Theory Companion Theory SW Core Self Dual norm inv  ba43290bbb15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L122-L125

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

theorem P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_norm_inv__ba43290bbb15 (x : F) (hx : x ≠ 0) : Algebra.norm ℚ x⁻¹ = (Algebra.norm ℚ x)⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«Core».«SelfDual».«norm_inv'» := P2M_GlobalTheory_CompanionTheory_SW_Core_SelfDual_norm_inv__ba43290bbb15
