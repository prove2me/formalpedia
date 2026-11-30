-- Prove2me | Theorems.hex_45.hex_bb.Thm_Formalism_L2_Host_Frame_mem_F_iff_real
-- name    : Formalism.L2.Host.Frame.mem_F_iff_real
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:31:46.865111+00:00
-- url     : https://prove2.me/theorems/45bbe7f5-b570-4a06-9292-76fd5b478eb6
-- title:
--   Frame: mem F iff real
-- statement:
--   The Frame construction uses the mem F iff real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/MemFIffReal.lean#L41-L45

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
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

theorem Formalism.L2.Host.Frame.mem_F_iff_real (x : H.E) : x ∈ H.F ↔ starRingEnd ℂ (T.ι (T.j x)) = T.ι (T.j x) := by sorry
