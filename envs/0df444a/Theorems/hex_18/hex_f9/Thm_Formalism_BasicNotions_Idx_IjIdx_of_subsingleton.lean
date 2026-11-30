-- Prove2me | Theorems.hex_18.hex_f9.Thm_Formalism_BasicNotions_Idx_IjIdx_of_subsingleton
-- name    : Formalism.BasicNotions.Idx.IjIdx_of_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:26:50.274204+00:00
-- url     : https://prove2.me/theorems/18f9b913-67d3-501b-acdf-a0767cb226b6
-- title:
--   Idx: Ij Idx of subsingleton
-- statement:
--   The Idx construction uses the Ij Idx of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L197-L202

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions

theorem Formalism.BasicNotions.Idx.IjIdx_of_subsingleton {D : D7} (X : DivX D) (μ : D.what₂.Tup) (j : ℕ) (w : D.what₂.places.Pl)
    [Subsingleton (X.MjH j).V] : IjIdx X μ j w = 0 := by sorry
