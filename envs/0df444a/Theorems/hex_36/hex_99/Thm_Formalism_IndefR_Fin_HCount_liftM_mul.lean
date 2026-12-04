-- Prove2me | Theorems.hex_36.hex_99.Thm_Formalism_IndefR_Fin_HCount_liftM_mul
-- name    : Formalism.IndefR.Fin.HCount.liftM_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:15:48.296773+00:00
-- url     : https://prove2.me/theorems/369933aa-25a1-5fb8-bd0b-f1b6ba08e962
-- title:
--   HCount: lift M mul
-- statement:
--   The HCount construction uses the lift M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L37-L39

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

theorem Formalism.IndefR.Fin.HCount.liftM_mul {l m n : Type*} [Fintype m] (M : Matrix l m L) (N : Matrix m n L) (hM : IntM O M) (hN : IntM O N) :
    (liftM O M hM * liftM O N hN).map O.subtype = M * N := by sorry
