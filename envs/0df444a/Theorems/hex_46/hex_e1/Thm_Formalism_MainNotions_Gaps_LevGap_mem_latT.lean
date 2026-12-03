-- Prove2me | Theorems.hex_46.hex_e1.Thm_Formalism_MainNotions_Gaps_LevGap_mem_latT
-- name    : Formalism.MainNotions.Gaps.LevGap.mem_latT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:42:27.33052+00:00
-- url     : https://prove2.me/theorems/46e14a97-3018-44b0-9cee-318e44d09bf3
-- title:
--   Lev Gap: mem lat T
-- statement:
--   The Lev Gap construction uses the mem lat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L174-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L174-L188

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

theorem Formalism.MainNotions.Gaps.LevGap.mem_latT {i0 : n} {pz : 𝓞 E} {x : n → E} :
    x ∈ latT i0 pz ↔ (∃ c : 𝓞 E, x i0 = (pz : E) * (c : E)) ∧
      ∀ i, i ≠ i0 → x i ∈ (algebraMap (𝓞 E) E).range := by sorry
