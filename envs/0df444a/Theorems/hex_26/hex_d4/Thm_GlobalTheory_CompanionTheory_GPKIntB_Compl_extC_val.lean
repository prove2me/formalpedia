-- Prove2me | Theorems.hex_26.hex_d4.Thm_GlobalTheory_CompanionTheory_GPKIntB_Compl_extC_val
-- name    : GlobalTheory.CompanionTheory.GPKIntB.Compl.extC_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:32.330038+00:00
-- url     : https://prove2.me/theorems/26d44238-e1b7-5261-a2fe-09955adaab6a
-- title:
--   Compl: ext C val
-- statement:
--   The Compl construction uses the ext C val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean#L21-L29

import Mathlib
import Definitions.hex_be.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
import Definitions.hex_1b.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3ComplexTorusIntegralNeTop
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection
open scoped NumberField.AdeleRing ValuativeRel ENNReal
open Ad3 Ad3.K Ad3.K.GPK GlobalTheory.CompanionTheory.GPKIntB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GPKIntB GlobalTheory.CompanionTheory.GPKIntB.Compl

theorem GlobalTheory.CompanionTheory.GPKIntB.Compl.extC_val (W : GL (Fin 3) ℂ → ℂ) (g : GL (Fin 3) ℂ) :
    extC W (Matrix.of.symm g.val) = W g := by sorry
