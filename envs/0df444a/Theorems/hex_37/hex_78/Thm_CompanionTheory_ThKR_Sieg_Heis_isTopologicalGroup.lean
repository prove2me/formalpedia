-- Prove2me | Theorems.hex_37.hex_78.Thm_CompanionTheory_ThKR_Sieg_Heis_isTopologicalGroup
-- name    : CompanionTheory.ThKR.Sieg.Heis.isTopologicalGroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:25:45.866891+00:00
-- url     : https://prove2.me/theorems/377875bd-3ada-5404-b2ca-1a4e10485d78
-- title:
--   Heis: is Topological Group
-- statement:
--   The Heis construction uses the is Topological Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelHaar.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelHaar.lean#L116-L123

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_UnipotentAdelicQuotients_HaarProductClosedCompact
import Definitions.hex_8f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarProductClosedCompactHolds
import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (β : A →+ A →+ B)
variable [TopologicalSpace A] [TopologicalSpace B]
variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

theorem CompanionTheory.ThKR.Sieg.Heis.isTopologicalGroup (hβ : Continuous fun p : A × A => β p.1 p.2) : IsTopologicalGroup (Heis β) := by sorry
