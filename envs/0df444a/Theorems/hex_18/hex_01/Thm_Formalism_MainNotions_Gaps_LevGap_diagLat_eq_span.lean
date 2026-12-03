-- Prove2me | Theorems.hex_18.hex_01.Thm_Formalism_MainNotions_Gaps_LevGap_diagLat_eq_span
-- name    : Formalism.MainNotions.Gaps.LevGap.diagLat_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:41:01.030217+00:00
-- url     : https://prove2.me/theorems/18016976-9351-5a12-baac-8ea954799fe3
-- title:
--   Lev Gap: diag Lat eq span
-- statement:
--   The Lev Gap construction uses the diag Lat eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L51-L67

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

theorem Formalism.MainNotions.Gaps.LevGap.diagLat_eq_span (a : n → E) :
    diagLat a = Submodule.span (𝓞 E) (Set.range fun i => (Pi.single i (a i) : n → E)) := by sorry
