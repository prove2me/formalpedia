-- Prove2me | Theorems.hex_0b.hex_f6.Thm_Formalism_IndefR_Fin_HCount_intM_inv_mul_iff
-- name    : Formalism.IndefR.Fin.HCount.intM_inv_mul_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:02.119741+00:00
-- url     : https://prove2.me/theorems/0bf61a01-aa88-56ad-ba13-d3fe439eae4f
-- title:
--   HCount: int M inv mul iff
-- statement:
--   The HCount construction uses the int M inv mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L336-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L336-L365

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

theorem Formalism.IndefR.Fin.HCount.intM_inv_mul_iff {ϖ : O} (hϖ : Irreducible ϖ) {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {M : GL n L} (h1 : IntM O (M : Matrix n n L))
    (h2 : IntM O ((ϖ : L) • ((M⁻¹ : GL n L) : Matrix n n L))) {t : Matrix n m L} (ht : IntM O t) :
    IntM O (((M⁻¹ : GL n L) : Matrix n n L) * t) ↔
      LinearMap.range (redM O t).mulVecLin ≤ LinearMap.range (redM O (M : Matrix n n L)).mulVecLin := by sorry
