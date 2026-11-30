-- Prove2me | Theorems.hex_1f.hex_e5.Thm_Formalism_InvariantFactorPaths_G7_lgN_mono
-- name    : Formalism.InvariantFactorPaths.G7.lgN_mono
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:56:45.662697+00:00
-- url     : https://prove2.me/theorems/1fe5d9b7-c2ac-4221-bd2b-6c9d911b2e96
-- title:
--   G7: lg N mono
-- statement:
--   The G7 construction uses the lg N mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ABArith.lean#L15-L21

import Mathlib
import Definitions.hex_e8.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementAB
import Definitions.hex_94.hex_82.Def_Formalism_GrowthSums_FactorialBaseGrowth_PathBasisOfCount
import Definitions.hex_bc.hex_27.Def_Formalism_GrowthSums_FactorialBaseGrowth_QuadraticExponentIdentity
import Definitions.hex_ea.hex_b3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_ABArith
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
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.GrowthSums (gamP rhoP gainG excessGain)

theorem Formalism.InvariantFactorPaths.G7.lgN_mono (p : ℕ) {x y : ℕ} (h : x ≤ y) : lgN p x ≤ lgN p y := by sorry
