-- Prove2me | Theorems.hex_3d.hex_e9.Thm_Formalism_IndefR_Fin_Refl_continuous_jI
-- name    : Formalism.IndefR.Fin.Refl.continuous_jI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:02:38.113988+00:00
-- url     : https://prove2.me/theorems/3de9f692-e601-5a0d-8fe9-d12c8175734e
-- title:
--   Refl: continuous j I
-- statement:
--   The Refl construction uses the continuous j I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean#L118-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/UniqPlugPl.lean#L118-L118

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
open Classical

theorem Formalism.IndefR.Fin.Refl.continuous_jI (w : InfinitePlace F) : Continuous (jI w) := by sorry
