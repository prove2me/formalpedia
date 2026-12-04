-- Prove2me | Theorems.hex_27.hex_17.Thm_GlobalTheory_CompanionTheory_OmCech_res_bijective_of_le
-- name    : GlobalTheory.CompanionTheory.OmCech.res_bijective_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:14.810332+00:00
-- url     : https://prove2.me/theorems/271769dc-775b-57ab-b963-e7558c34c6f5
-- title:
--   Om Cech: res bijective of le
-- statement:
--   The Om Cech construction uses the res bijective of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormsToCechBijective.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormsToCechBijective.lean#L14-L17

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_8c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmCech

theorem GlobalTheory.CompanionTheory.OmCech.res_bijective_of_le {T : TopCat.{0}} (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{0}) {V W : Opens T}
    (h : V ≤ W) (h' : W ≤ V) : Function.Bijective (res P h) := by sorry
