-- Prove2me | Theorems.hex_42.hex_0d.Thm_GlobalTheory_CompactOpenIntegers_closed_unitary
-- name    : GlobalTheory.CompactOpenIntegers.closed_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:24:44.801651+00:00
-- url     : https://prove2.me/theorems/420d5f4e-85b7-5fd8-a9ed-2e98aa5fb601
-- title:
--   Compact Open Integers: closed unitary
-- statement:
--   The Compact Open Integers construction uses the closed unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L521-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L521-L524

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompactOpenIntegers.closed_unitary [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {σ : S →+* S} (hσ : Continuous σ)
    (J : Matrix n n S) : IsClosed (Formalism.UG.UJ σ J : Set (GL n S)) := by sorry
