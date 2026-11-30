-- Prove2me | Theorems.hex_29.hex_9c.Thm_Formalism_L2_FormalSeriesBounds_AllStart_linAct_sum
-- name    : Formalism.L2.FormalSeriesBounds.AllStart.linAct_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:52:44.246722+00:00
-- url     : https://prove2.me/theorems/299c3dc7-c63f-5563-a281-10bd857c7946
-- title:
--   All Start: lin Act sum
-- statement:
--   The All Start construction uses the lin Act sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAllStart.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAllStart.lean#L21-L26

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
open Formalism.L2.FormalSeriesBounds.AllStart
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.AllStart.linAct_sum {dd : ℕ} (φ : Pt C 1 dd) {ι : Type} (S : Finset ι) (w : ι → C) (u : ι → Fin dd → C) :
    linAct φ (∑ c ∈ S, w c • u c) = ∑ c ∈ S, w c • linAct φ (u c) := by sorry
