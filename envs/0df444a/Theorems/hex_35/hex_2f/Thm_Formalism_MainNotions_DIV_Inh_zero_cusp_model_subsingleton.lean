-- Prove2me | Theorems.hex_35.hex_2f.Thm_Formalism_MainNotions_DIV_Inh_zero_cusp_model_subsingleton
-- name    : Formalism.MainNotions.DIV.Inh.zero_cusp_model_subsingleton
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:49.278937+00:00
-- url     : https://prove2.me/theorems/352fc3ae-3478-5729-99b5-983964da151c
-- title:
--   Inh: zero cusp model subsingleton
-- statement:
--   The Inh construction uses the zero cusp model subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightFamilies.lean#L77-L79

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.DIV.Inh.zero_cusp_model_subsingleton (D : D7) (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O) (j : ℕ)
    (w : Formalism.MainNotions.WeightFamilies.Wt D j) : Subsingleton ((zeroCuspModel D K e).Cusp j w) := by sorry
