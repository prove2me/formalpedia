-- Prove2me | Theorems.hex_30.hex_85.Thm_Formalism_L2_Host_CharEx_aFi_mem
-- name    : Formalism.L2.Host.CharEx.aFi_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:03:34.70931+00:00
-- url     : https://prove2.me/theorems/3085a4ed-4aeb-4918-86ed-8ea6451ea97b
-- title:
--   Char Ex: a Fi mem
-- statement:
--   The Char Ex construction uses the a Fi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExHost.lean#L31-L32

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]

theorem Formalism.L2.Host.CharEx.aFi_mem (w : InfinitePlace F) (k : Fˣ) : (aFi F w k : Ideles L) ∈ unitF (L := L) F := by sorry
