-- Prove2me | Theorems.hex_38.hex_9b.Thm_Formalism_MainNotions_DIV_Inh_resc_norm
-- name    : Formalism.MainNotions.DIV.Inh.resc_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:37:13.199249+00:00
-- url     : https://prove2.me/theorems/389ba84e-e71c-43c1-81f3-7cae7da21bb9
-- title:
--   Inh: resc norm
-- statement:
--   The Inh construction uses the resc norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/NonemptyCoefficientFieldPrime.lean#L39-L39

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)

theorem Formalism.MainNotions.DIV.Inh.resc_norm (x : WithAbs (rescAbs K s hs)) : ‖x‖ = ‖x.ofAbs‖ ^ s := by sorry
