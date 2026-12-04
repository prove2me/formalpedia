-- Prove2me | Theorems.hex_40.hex_1b.Thm_Formalism_IndefR_Fin_HCount_exists_mul_of_range_le
-- name    : Formalism.IndefR.Fin.HCount.exists_mul_of_range_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:38.594127+00:00
-- url     : https://prove2.me/theorems/401be7bb-48cf-5c77-b90b-be553488e0d4
-- title:
--   HCount: exists mul of range le
-- statement:
--   The HCount construction uses the exists mul of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L314-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L314-L330

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]

theorem Formalism.IndefR.Fin.HCount.exists_mul_of_range_le {K : Type*} [Field K] {n m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n m K} {B : Matrix n p K} (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ Y : Matrix p m K, A = B * Y := by sorry
