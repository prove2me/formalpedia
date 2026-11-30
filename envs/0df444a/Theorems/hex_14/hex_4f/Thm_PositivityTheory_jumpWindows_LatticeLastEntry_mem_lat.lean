-- Prove2me | Theorems.hex_14.hex_4f.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_mem_lat
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.mem_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:01.95834+00:00
-- url     : https://prove2.me/theorems/144fff50-5c38-59f4-9564-2a6996a8c29a
-- title:
--   Lattice Last Entry: mem lat
-- statement:
--   The Lattice Last Entry construction uses the mem lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L289-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L289-L290

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type} [Fintype ι]

theorem PositivityTheory.jumpWindows.LatticeLastEntry.mem_lat {γ : ValueGroupWithZero F} {y : ι → F} : y ∈ (lat γ : AddSubgroup (ι → F)) ↔ ∀ t, valuation F (y t) ≤ γ := by sorry
