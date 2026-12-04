-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.intM_of_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:39:39.424606+00:00
-- url     : https://prove2.me/submissions/4feb6275-e54b-4d2d-aed9-ebbca34c6199

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_22.hex_4b.Thm_Formalism_IndefR_Fin_HCount_mem_GLint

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
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {g : GL n L} (hg : g ∈ Formalism.UG.GLint n O) :
    IntM O (g : Matrix n n L) := ((mem_GLint O g).1 hg).1
end Formalism.IndefR.Fin.HCount
