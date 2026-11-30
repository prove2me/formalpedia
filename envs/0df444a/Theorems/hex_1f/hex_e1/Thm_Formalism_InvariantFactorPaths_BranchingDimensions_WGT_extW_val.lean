-- Prove2me | Theorems.hex_1f.hex_e1.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_WGT_extW_val
-- name    : Formalism.InvariantFactorPaths.BranchingDimensions.WGT.extW_val
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:34:31.078466+00:00
-- url     : https://prove2.me/theorems/1fe131eb-2dfa-4922-ac5e-3b0ef5fe6fc6
-- title:
--   WGT: ext W val
-- statement:
--   The WGT construction uses the ext W val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/WeylGT.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/WeylGT.lean#L18-L19

import Definitions.hex_7b.hex_52.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementW
import Definitions.hex_b9.hex_07.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_AntitoneOfMemGtBox
import Definitions.hex_ee.hex_95.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_WeylGT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Formalism.InvariantFactorPaths.BranchingDimensions.WGT
open Formalism.InvariantFactorPaths.GelfandTsetlinBases (gtBox dGT stripsUp)

theorem Formalism.InvariantFactorPaths.BranchingDimensions.WGT.extW_val {n : ℕ} (la : Fin n → ℤ) (i : Fin n) : extW la i.val = la i := by sorry
