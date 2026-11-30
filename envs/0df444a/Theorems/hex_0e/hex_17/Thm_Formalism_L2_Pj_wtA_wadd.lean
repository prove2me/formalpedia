-- Prove2me | Theorems.hex_0e.hex_17.Thm_Formalism_L2_Pj_wtA_wadd
-- name    : Formalism.L2.Pj.wtA_wadd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:27:22.14211+00:00
-- url     : https://prove2.me/theorems/0e17c15c-8c51-452c-ac11-3b68d992cbb9
-- title:
--   Pj: wt A wadd
-- statement:
--   The Pj construction uses the wt A wadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L71-L78

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}

theorem Formalism.L2.Pj.wtA_wadd {j : ℕ} (w w' : WeightFamilies.Wt D j) : wtA (WeightAlgebra.wadd w w') = wtA w + wtA w' := by sorry
