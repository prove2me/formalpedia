-- Prove2me | Theorems.hex_27.hex_1d.Thm_Formalism_L2_SG_Pf_LsNc5_inj_at
-- name    : Formalism.L2.SG.Pf.LsNc5.inj_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:34:09.036601+00:00
-- url     : https://prove2.me/theorems/271d66c7-d631-5498-a82d-c38df5e827ca
-- title:
--   Ls Nc5: inj at
-- statement:
--   The Ls Nc5 construction uses the inj at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L96-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L96-L308

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.LsNc5.inj_at {s s' : X.B.I.Ginf} (hs : s ∈ X.NinfU u) (hs' : s' ∈ X.NinfU u)
    (hk : kap X u s = kap X u s') : uMat (s v) = uMat (s' v) := by sorry
