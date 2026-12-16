-- Prove2me | Theorems.hex_04.hex_2f.Thm_Formalism_MainNotions_G_CmpJ_PCard_finrank_M_sigma
-- name    : Formalism.MainNotions.G.CmpJ.PCard.finrank_M_sigma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:13:06.793803+00:00
-- url     : https://prove2.me/theorems/042f98c5-97b4-52b6-99f5-b10aeb52beba
-- title:
--   PCard: finrank M sigma
-- statement:
--   The PCard construction uses the finrank M sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L58-L73

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {p : ℕ} (G : GAtP p)

theorem Formalism.MainNotions.G.CmpJ.PCard.finrank_M_sigma [IsFractionRing G.O G.Kf] [Module.Finite G.O G.M] {Ch : Type} (cmpt : Ch → Type) [∀ β, Fintype (cmpt β)]
    (eC : (Σ β, cmpt β) ≃ G.comp) (s : Finset Ch) (hs : ∀ β (_ : cmpt β), β ∈ s) :
    finrank G.O G.M = ∑ β ∈ s, finrank G.O (gatCh G fun a : cmpt β => eC ⟨β, a⟩).M := by sorry
