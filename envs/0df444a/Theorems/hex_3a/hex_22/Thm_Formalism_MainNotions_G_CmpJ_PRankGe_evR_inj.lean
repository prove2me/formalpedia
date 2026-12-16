-- Prove2me | Theorems.hex_3a.hex_22.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_evR_inj
-- name    : Formalism.MainNotions.G.CmpJ.PRankGe.evR_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:35:57.250737+00:00
-- url     : https://prove2.me/theorems/3a221f85-20cd-58d5-8d76-db134b5067a1
-- title:
--   PRank Ge: ev R inj
-- statement:
--   The PRank Ge construction uses the ev R inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypRankGe.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypRankGe.lean#L108-L112

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PRankGe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct
variable {p : ℕ} (H : GAtP p)
variable {Cl : Type} [Fintype Cl]

theorem Formalism.MainNotions.G.CmpJ.PRankGe.evR_inj {rep : Cl → H.comp × H.P.Tup} (hc : Cover H rep) : Function.Injective (evR H rep) := by sorry
