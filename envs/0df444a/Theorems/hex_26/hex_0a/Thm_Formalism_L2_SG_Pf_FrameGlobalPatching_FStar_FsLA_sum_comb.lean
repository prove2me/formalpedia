-- Prove2me | Theorems.hex_26.hex_0a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_sum_comb
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.sum_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:49:49.258464+00:00
-- url     : https://prove2.me/theorems/260aed3a-4272-5d96-8958-cae80de9a7f2
-- title:
--   Fs LA: sum comb
-- statement:
--   The Fs LA construction uses the sum comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L130-L134

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.sum_comb {m n : Type*} [Fintype m] [Fintype n] (u : m → S.V) (A : Matrix m n E) (v : n → E) :
    ∑ b, v b • comb S u A b = ∑ i, (A *ᵥ v) i • u i := by sorry
