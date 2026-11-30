-- Prove2me | Theorems.hex_1c.hex_24.Thm_Formalism_IndefR_Fin_Refl_mul_jI
-- name    : Formalism.IndefR.Fin.Refl.mul_jI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:02:43.316046+00:00
-- url     : https://prove2.me/theorems/1c24ff21-dd2b-506b-b50b-ca103def2d6c
-- title:
--   Refl: mul j I
-- statement:
--   The Refl construction uses the mul j I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean#L62-L71

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.Refl.mul_jI (w : InfinitePlace F) (a : AF F) (y : w.Completion) : a * jI w y = jI w (piI w a * y) := by sorry
