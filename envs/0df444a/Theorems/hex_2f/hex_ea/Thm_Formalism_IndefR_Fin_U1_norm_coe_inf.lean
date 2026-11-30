-- Prove2me | Theorems.hex_2f.hex_ea.Thm_Formalism_IndefR_Fin_U1_norm_coe_inf
-- name    : Formalism.IndefR.Fin.U1.norm_coe_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:48.50743+00:00
-- url     : https://prove2.me/theorems/2fea458a-80fe-5fd2-8891-5eed76fdbabf
-- title:
--   U1: norm coe inf
-- statement:
--   The U1 construction uses the norm coe inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L12-L16

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.norm_coe_inf (w : InfinitePlace F) (x : F) : ‖(x : w.Completion)‖ = w x := by sorry
