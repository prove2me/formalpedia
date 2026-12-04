-- Prove2me | Theorems.hex_2f.hex_78.Thm_GlobalTheory_Published_InducedCharacterSupport_indModule
-- name    : GlobalTheory.Published.InducedCharacterSupport.indModule
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:14:50.067156+00:00
-- url     : https://prove2.me/theorems/2f787aed-e64a-5295-95f8-16ac5c13ea32
-- title:
--   Induced Character Support: ind Module
-- statement:
--   The Induced Character Support construction uses the ind Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L312-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L312-L316

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HCChar

theorem GlobalTheory.Published.InducedCharacterSupport.indModule (h : InducedCharacterSupport) {n : ℕ} {ε : Fin n → Bool}
    (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (I : IndModule ε) (ha : I.a ≠ 0) : ∃ Θ, IsGlobalChar μ I.rep Θ ∧
      ∀ g, IsRegSS (ujMat ε g) → (∀ x, x * g * x⁻¹ ∉ flagM ε I.W) → Θ g = 0 := by sorry
