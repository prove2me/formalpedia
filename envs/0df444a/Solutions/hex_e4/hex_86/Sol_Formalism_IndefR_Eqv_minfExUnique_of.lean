-- Prove2me | solution 1 for Formalism.IndefR.Eqv.minfExUnique_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:44.276806+00:00
-- url     : https://prove2.me/submissions/c0affdf7-3b11-454d-9d5f-42b1a3ede4c2

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_53.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUnique
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
import Theorems.hex_02.hex_e1.Thm_Formalism_IndefR_Eqv_minfDensity_ne_zero
import Theorems.hex_fd.hex_a8.Thm_Formalism_IndefR_Eqv_minfDensity_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
namespace Formalism.IndefR.Eqv
theorem _root_.solution (h : Formalism.IndefR.Leaf.MinfExistsUnique) : MinfExUnique :=
  fun p q => h p q _ (minfDensity_ne_zero (p + q)) (minfDensity_ne_top (p + q))
end Formalism.IndefR.Eqv
