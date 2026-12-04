-- Prove2me | Theorems.hex_09.hex_e8.Thm_Formalism_L2_SG_NGAnalytic_nuQOK_sc
-- name    : Formalism.L2.SG.NGAnalytic.nuQOK_sc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:36:30.954626+00:00
-- url     : https://prove2.me/theorems/09e89656-15bc-5e40-b03f-157171a780d3
-- title:
--   NGAnalytic: nu QOK sc
-- statement:
--   The NGAnalytic construction uses the nu QOK sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L257-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L257-L281

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.NGAnalytic.nuQOK_sc (s : X.B.I.Ginf → NNReal) (hs1 : ∀ γ, Formalism.L2.SG.RealObj.RegX X u u' γ → s γ = 1)
    (hs0 : ∀ γ, 0 < s γ) (ν : X.B.I.Ginf → Measure X.B.I.Ginf) (h : Formalism.L2.SG.RealObj.NuQOK X u u' ν) :
    Formalism.L2.SG.RealObj.NuQOK X u u' (sc s ν) := by sorry
