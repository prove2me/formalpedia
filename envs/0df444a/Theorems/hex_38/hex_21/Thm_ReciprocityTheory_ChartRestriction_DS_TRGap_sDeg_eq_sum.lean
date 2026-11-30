-- Prove2me | Theorems.hex_38.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sDeg_eq_sum
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:30:44.862123+00:00
-- url     : https://prove2.me/theorems/3821bbb2-e6fb-5495-a506-ecab62f57f1b
-- title:
--   TRGap: s Deg eq sum
-- statement:
--   The TRGap construction uses the s Deg eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L101-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L101-L113

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg_eq_sum (ε : Fin n → Bool) :
    (sDeg ε : ℝ) = ∑ a ∈ plusIdx ε, (rhoHol ε - rhoN ε) a := by sorry
