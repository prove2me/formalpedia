-- Prove2me | Theorems.hex_10.hex_4e.Thm_Formalism_IndefR_Tow_SobPf_KFin_avgKFin_holds
-- name    : Formalism.IndefR.Tow.SobPf.KFin.avgKFin_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:28:32.353477+00:00
-- url     : https://prove2.me/theorems/104e42a3-f997-5da9-8d5d-07c88e68ab87
-- title:
--   KFin: avg KFin holds
-- statement:
--   The KFin construction uses the avg KFin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKFin.lean#L12-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKFin.lean#L12-L77

import Definitions.hex_c5.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_TotalDegreeBindLe
import Definitions.hex_22.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.KFin

theorem Formalism.IndefR.Tow.SobPf.KFin.avgKFin_holds : AvgKFin := by sorry
