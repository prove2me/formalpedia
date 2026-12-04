-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.redM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:54:05.059105+00:00
-- url     : https://prove2.me/submissions/3395a1a5-c0ab-4dfc-9ccb-36047eb05f40

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_36.hex_99.Thm_Formalism_IndefR_Fin_HCount_liftM_mul
import Theorems.hex_41.hex_8c.Thm_Formalism_IndefR_Fin_HCount_redM_map
import Theorems.hex_d0.hex_30.Thm_Formalism_IndefR_Fin_HCount_redM_eq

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
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {l m n : Type*} [Fintype m] {M : Matrix l m L} {N : Matrix m n L} (hM : IntM O M) (hN : IntM O N) :
    redM O (M * N) = redM O M * redM O N := by
  rw [← liftM_mul O M N hM hN, redM_map, Matrix.map_mul, redM_eq O M hM, redM_eq O N hN]
end Formalism.IndefR.Fin.HCount
