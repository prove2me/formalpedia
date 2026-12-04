-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.latT_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:52.26064+00:00
-- url     : https://prove2.me/submissions/c9e47b29-11ef-403f-9a25-f07797d88639

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_46.hex_e1.Thm_Formalism_MainNotions_Gaps_LevGap_mem_latT
import Theorems.hex_05.hex_48.Thm_Formalism_MainNotions_Gaps_LevGap_mem_dualSet_latT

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
variable (σ : E →+* E) {i0 : n} {pz : 𝓞 E} {T : ℕ}
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (hpz : (pz : E) * σ (pz : E) = (T : E)) :
    ∀ x ∈ latT i0 pz, x ∈ dualSet σ 1 (latT i0 pz) := by
  intro x hx
  obtain ⟨⟨c, hc⟩, h1⟩ := mem_latT.1 hx
  refine (mem_dualSet_latT σ).2 ⟨⟨(T : 𝓞 E) * c, ?_⟩, h1⟩
  rw [hc, map_mul, map_natCast, ← hpz]
  ring
end Formalism.MainNotions.Gaps.LevGap
