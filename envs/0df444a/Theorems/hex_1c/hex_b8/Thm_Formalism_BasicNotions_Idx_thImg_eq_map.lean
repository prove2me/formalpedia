-- Prove2me | Theorems.hex_1c.hex_b8.Thm_Formalism_BasicNotions_Idx_thImg_eq_map
-- name    : Formalism.BasicNotions.Idx.thImg_eq_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:11:27.138085+00:00
-- url     : https://prove2.me/theorems/1cb88517-4e4a-4b51-b291-f0ad211fa36c
-- title:
--   Idx: th Img eq map
-- statement:
--   The Idx construction uses the th Img eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L155-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L155-L164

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
variable (D : D7)
variable {D} (X : DivX D)

theorem Formalism.BasicNotions.Idx.thImg_eq_map (μ : D.what₂.Tup) (j : ℕ)
    (h : ∀ x : D.what₂.MtL μ j, ∃ y, X.jM j y = D.what₂.thetaP μ j (D.what₂.jMt μ j x))
    (A : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j)) :
    thImg X μ j A = A.map ((thetaL X μ j h).restrictScalars (𝓞 D.what₂.LL)) := by sorry
