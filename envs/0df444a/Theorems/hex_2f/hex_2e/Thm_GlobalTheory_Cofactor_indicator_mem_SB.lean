-- Prove2me | Theorems.hex_2f.hex_2e.Thm_GlobalTheory_Cofactor_indicator_mem_SB
-- name    : GlobalTheory.Cofactor.indicator_mem_SB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:46:13.636091+00:00
-- url     : https://prove2.me/theorems/2f2ea931-95a6-59b3-a6a8-165065a109b5
-- title:
--   Cofactor: indicator mem SB
-- statement:
--   The Cofactor construction uses the indicator mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodicMeasurableSchwartzBound.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodicMeasurableSchwartzBound.lean#L81-L90

import Mathlib
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodicMeasurableSchwartzBound
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.WeilM GlobalTheory.AdelicU
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical Topology ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Cofactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.Cofactor.indicator_mem_SB {X : Type} [TopologicalSpace X] [T2Space X] {U : Set X} (hc : IsCompact U) (ho : IsOpen U) :
    U.indicator (1 : X → ℂ) ∈ GlobalTheory.WeilM.SB X := by sorry
