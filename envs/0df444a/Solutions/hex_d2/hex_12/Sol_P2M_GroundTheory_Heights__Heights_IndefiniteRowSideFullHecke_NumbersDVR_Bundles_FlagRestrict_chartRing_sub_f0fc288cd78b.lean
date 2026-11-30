-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartRing_sub_f0fc288cd78b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:41.782888+00:00
-- url     : https://prove2.me/submissions/b3500fa4-494a-4951-a988-01297d3e3b3f

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_70.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_seg_ratio_83edc6986f35

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k}
    (hs : mseg (genPt (kap O) Q) s ≠ 0) {a : Ω} (ha : a ∈ chartRing O (mseg x) s) :
    a ∈ locAlg x Q ∧ rs x Q a ∈ chartRing (kap O) (mseg (genPt (kap O) Q)) s := by
  have h : chartRing O (mseg x) s ≤ goodSub x Q hPQ s := Algebra.adjoin_le (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨h1, h2⟩ := seg_ratio hPQ hs t
    exact ⟨h1, h2 ▸ div_mem_chartRing _ _ _⟩)
  exact h ha
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
