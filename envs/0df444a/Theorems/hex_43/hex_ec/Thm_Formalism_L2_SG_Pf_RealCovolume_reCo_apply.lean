-- Prove2me | Theorems.hex_43.hex_ec.Thm_Formalism_L2_SG_Pf_RealCovolume_reCo_apply
-- name    : Formalism.L2.SG.Pf.RealCovolume.reCo_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T06:09:26.526831+00:00
-- url     : https://prove2.me/theorems/43ec4144-0c84-5649-b315-789be34a9a8f
-- title:
--   Real Covolume: re Co apply
-- statement:
--   The Real Covolume construction uses the re Co apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RealCovolume.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RealCovolume.lean#L23-L24

import Mathlib
import Definitions.hex_fc.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RealCovolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RealCovolume
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem Formalism.L2.SG.Pf.RealCovolume.reCo_apply (a : ι → κ → ℂ) (p : ι × κ × Fin 2) :
    reCo a p = if p.2.2 = 0 then (a p.1 p.2.1).re else (a p.1 p.2.1).im := by sorry
