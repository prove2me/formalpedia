-- Prove2me | Theorems.hex_0b.hex_56.Thm_GlobalTheory_CompactOpenIntegers_open_comap
-- name    : GlobalTheory.CompactOpenIntegers.open_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:24:22.268919+00:00
-- url     : https://prove2.me/theorems/0b56ee02-7c8b-51a6-8538-74fcfef1cf3d
-- title:
--   Compact Open Integers: open comap
-- statement:
--   The Compact Open Integers construction uses the open comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L110-L112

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
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompactOpenIntegers.open_comap {π : G →* G} (hπ : Continuous π) {H J : Subgroup G} (hH : ∀ g, π g ∈ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) : IsOpen (J.comap π : Set G) := by sorry
