-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.mem_diagLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:45:10.600013+00:00
-- url     : https://prove2.me/submissions/c7ce50d7-47a5-4e9b-9e52-666c6a22f973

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
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {a : n → E} {x : n → E} :
    x ∈ diagLat a ↔ ∀ i, ∃ c : 𝓞 E, x i = a i * (c : E) := by
  constructor
  · rintro ⟨c, rfl⟩ i
    exact ⟨c i, rfl⟩
  · intro h
    choose c hc using h
    exact ⟨c, funext fun i => (hc i).symm⟩
end Formalism.MainNotions.Gaps.LevGap
