-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.IsAv.cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:40:52.286998+00:00
-- url     : https://prove2.me/submissions/59ccf932-3f3c-4512-83ad-5f5d7f5a419c

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_0b.hex_6d.Thm_PositivityTheory_ThKEnd_Two_Lat_isAv_prob
import Theorems.hex_67.hex_7c.Thm_PositivityTheory_ThKEnd_Two_Lat_bound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}
namespace PositivityTheory.ThKEnd.Two
namespace IsAv
theorem _root_.solution [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [FirstCountableTopology H] (L : Lat Γ)
    (h : IsAv Γ ι f c) (hι : Continuous ι) (hc : Continuous f) (hf : ∀ γ ∈ Γ, ∀ x, f (ι γ * x) = f x) : Continuous c := by
  obtain ⟨lam, hl, h2⟩ := L.isAv_prob (H := H)
  rw [funext (h2 ι f c h)]
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨M, hM⟩ := L.bound hι hc hf hK
  exact continuousAt_of_dominated (bound := fun _ => M) (.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.eventually_of_mem hx fun y hy => .of_forall fun u => hM u y hy) (integrable_const M)
    (.of_forall fun u => Continuous.continuousAt (by fun_prop))
end IsAv
end PositivityTheory.ThKEnd.Two
