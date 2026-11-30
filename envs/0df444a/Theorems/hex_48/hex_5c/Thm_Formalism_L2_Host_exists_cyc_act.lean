-- Prove2me | Theorems.hex_48.hex_5c.Thm_Formalism_L2_Host_exists_cyc_act
-- name    : Formalism.L2.Host.exists_cyc_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:40.299854+00:00
-- url     : https://prove2.me/theorems/485cf938-b97e-58df-9f0f-cf9a5f9bfbc5
-- title:
--   Host: exists cyc act
-- statement:
--   The Host construction uses the exists cyc act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/ExistsCycAct.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/ExistsCycAct.lean#L17-L35

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_60.hex_89.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostRam
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IntermediateField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.L2.Host.exists_cyc_act (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ s : Qb ≃ₐ[ℚ] Qb, ∀ z ∈ mus N, s z = z ^ (u : ZMod N).val := by sorry
