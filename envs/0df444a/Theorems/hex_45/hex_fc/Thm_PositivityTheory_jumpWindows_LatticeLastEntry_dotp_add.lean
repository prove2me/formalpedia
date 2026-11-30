-- Prove2me | Theorems.hex_45.hex_fc.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_dotp_add
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.dotp_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:03.309245+00:00
-- url     : https://prove2.me/theorems/45fcb4f3-873b-5f68-a91e-41c79f293dbf
-- title:
--   Lattice Last Entry: dotp add
-- statement:
--   The Lattice Last Entry construction uses the dotp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L29-L30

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
variable {R : Type} [CommRing R] {a m : ℕ}

theorem PositivityTheory.jumpWindows.LatticeLastEntry.dotp_add {ι : Type} [Fintype ι] (ξ y y' : ι → R) : dotp ξ (y + y') = dotp ξ y + dotp ξ y' := by sorry
