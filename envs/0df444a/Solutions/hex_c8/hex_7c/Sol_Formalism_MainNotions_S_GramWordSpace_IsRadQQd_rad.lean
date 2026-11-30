-- Prove2me | solution 1 for Formalism.MainNotions.S.GramWordSpace.IsRadQQd.rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:04:05.099289+00:00
-- url     : https://prove2.me/submissions/7733c65f-b9eb-4764-bfba-ad1cd87a7f3a

import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology NumberField
open scoped ContDiff ComplexOrder nonZeroDivisors
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.GramWordSpace
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.S.GramWordSpace
namespace IsRadQQd
theorem _root_.solution {L : Lev} {R : ℂ → Matrix (Fin 2) (Fin 2) L.POp} (h : IsRadQQd L R) : L.IsRadQQ R := by
  exact h.1
end IsRadQQd
end Formalism.MainNotions.S.GramWordSpace
