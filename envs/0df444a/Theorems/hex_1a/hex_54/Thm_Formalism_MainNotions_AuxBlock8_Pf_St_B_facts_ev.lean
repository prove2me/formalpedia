-- Prove2me | Theorems.hex_1a.hex_54.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_B_facts_ev
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.B.facts_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:40.963536+00:00
-- url     : https://prove2.me/theorems/1a5409b9-7418-5f37-90e6-289a93f51017
-- title:
--   B: facts ev
-- statement:
--   The B construction uses the facts ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNumB.lean#L159-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNumB.lean#L159-L355

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B
set_option maxHeartbeats 8000000

theorem Formalism.MainNotions.AuxBlock8.Pf.St.B.facts_ev (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (hC31 : 0 < C31) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ParameterChoice' D L → adm5 D L K (eps / 48) → Facts D L K C31 (L.sc.b ^ (x ^ (-(eps / 2)))) := by sorry
