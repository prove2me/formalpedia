-- Prove2me | Theorems.hex_0f.hex_e9.Thm_GlobalTheory_exists_primitiveRoot_coeffRing_of_good
-- name    : GlobalTheory.exists_primitiveRoot_coeffRing_of_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:46.914644+00:00
-- url     : https://prove2.me/theorems/0fe9f2eb-34e1-5e79-bec0-8226f03f85cc
-- title:
--   Global Theory: exists primitive Root coeff Ring of good
-- statement:
--   The Global Theory construction uses the exists primitive Root coeff Ring of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimitiveRootCoeffRingOfGood.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimitiveRootCoeffRingOfGood.lean#L7-L27

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory

theorem GlobalTheory.exists_primitiveRoot_coeffRing_of_good {l : ℕ} [Fact l.Prime] (K LL : FinExt l)
    (h : Good K 1 LL) : ∃ ζ : ↥(OL LL), IsPrimitiveRoot ζ l := by sorry
