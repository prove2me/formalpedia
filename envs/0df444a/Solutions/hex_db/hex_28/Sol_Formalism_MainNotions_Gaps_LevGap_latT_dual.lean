-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.latT_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:46.903046+00:00
-- url     : https://prove2.me/submissions/73240868-ee3a-4a26-87ff-8ec596680c9d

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
    ∀ y ∈ dualSet σ 1 (latT i0 pz), (T : E) • y ∈ latT i0 pz := by
  intro y hy
  obtain ⟨⟨c, hc⟩, h1⟩ := (mem_dualSet_latT σ).1 hy
  refine mem_latT.2 ⟨⟨c, ?_⟩, fun i hi => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, RingOfIntegers.coe_eq_algebraMap c, hc, ← hpz]
    ring
  · obtain ⟨d, hd⟩ := h1 i hi
    exact ⟨(T : 𝓞 E) * d, by rw [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, hd]⟩
end Formalism.MainNotions.Gaps.LevGap
