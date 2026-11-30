-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resLat_overlap_0ef49dfed13a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:37.758485+00:00
-- url     : https://prove2.me/submissions/e191132d-a447-4379-9373-a807263a273e

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_7d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mseg_ne_zero_a629a2409ed5
import Theorems.hex_38.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_smul_c101152b41e5
import Theorems.hex_d4.hex_20.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_mem_resLat_9f657da7982b
import Theorems.hex_74.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_pow_5319fab34727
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s t : ∀ k, ι k}
    (hs : mseg (genPt (kap O) Q) s ≠ 0) (ht : mseg (genPt (kap O) Q) t ≠ 0) {e : resFibre O x Q B}
    (he : e ∈ resLat O x Q B s) : ∃ m : ℕ,
      (mseg (genPt (kap O) Q) s / mseg (genPt (kap O) Q) t) ^ m • e ∈ resLat O x Q B t := by
  obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 he
  rw [AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨m, hm⟩ := B.overlap s t (mseg_ne_zero hPQ hs) (mseg_ne_zero hPQ ht) _ hy
  obtain ⟨h1, h2⟩ := seg_ratio (x := x) hPQ ht s
  refine ⟨m, ?_⟩
  rw [← h2, ← rs_pow hPQ h1, ← resMap_smul hPQ (pow_mem h1 m) y]
  exact resMap_mem_resLat hm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
