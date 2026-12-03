-- Prove2me | Theorems.hex_3c.hex_46.Thm_Formalism_MainNotions_Gaps_LevGap_relIndex_diagLat
-- name    : Formalism.MainNotions.Gaps.LevGap.relIndex_diagLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:40:58.187476+00:00
-- url     : https://prove2.me/theorems/3c46fffd-9529-5093-a7d8-899e50858073
-- title:
--   Lev Gap: rel Index diag Lat
-- statement:
--   The Lev Gap construction uses the rel Index diag Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L125-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L125-L150

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
variable (σ : E →+* E)

theorem Formalism.MainNotions.Gaps.LevGap.relIndex_diagLat {b : n → E} (hb : ∀ i, b i ≠ 0) (c : n → 𝓞 E) :
    (diagLat fun i => b i * (c i : E)).toAddSubgroup.relIndex (diagLat b).toAddSubgroup =
      ∏ i, Ideal.absNorm (Ideal.span {c i}) := by sorry
