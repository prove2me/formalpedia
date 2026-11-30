-- Prove2me | Theorems.hex_1c.hex_55.Thm_GlobalTheory_CompanionTheory_GrForm_AffCover_stCover
-- name    : GlobalTheory.CompanionTheory.GrForm.AffCover.stCover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:49.563055+00:00
-- url     : https://prove2.me/theorems/1c55d3d3-8306-5f4a-aa11-81c54e535959
-- title:
--   Aff Cover: st Cover
-- statement:
--   The Aff Cover construction uses the st Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFormCover.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFormCover.lean#L24-L47

import Mathlib
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_67.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCoverStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_09.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrForm GlobalTheory.CompanionTheory.GrForm.AffCover

theorem GlobalTheory.CompanionTheory.GrForm.AffCover.stCover : GlobalTheory.CompanionTheory.GrForm.StCover := by sorry
