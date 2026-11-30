-- Prove2me | Theorems.hex_11.hex_8f.Thm_Formalism_L2_Host_Frame_emb_eq_of_acts
-- name    : Formalism.L2.Host.Frame.emb_eq_of_acts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:03:47.193836+00:00
-- url     : https://prove2.me/theorems/118ff5a8-e630-55e0-b788-fc25f3185f44
-- title:
--   Frame: emb eq of acts
-- statement:
--   The Frame construction uses the emb eq of acts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L94-L98

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)

theorem Formalism.L2.Host.Frame.emb_eq_of_acts {g : R.GG} {s : H.EQ →ₐ[ℚ] Qb} (hs : H.ActsAs s g) (x : H.E) :
    H.emb g x = T.ι (s (T.iso x)) := by sorry
