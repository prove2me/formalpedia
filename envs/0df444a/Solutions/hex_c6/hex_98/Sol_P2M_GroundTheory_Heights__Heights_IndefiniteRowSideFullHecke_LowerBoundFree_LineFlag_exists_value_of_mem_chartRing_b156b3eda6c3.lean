-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_exists_value_of_mem_chartRing_b156b3eda6c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:27:31.06916+00:00
-- url     : https://prove2.me/submissions/36ffd66b-1084-4cf1-a3fe-60b64fcae6cf

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_ef.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
import Theorems.hex_87.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_mul_7ea2eb35845c
import Theorems.hex_0f.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_add_a9258566c667
import Theorems.hex_25.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_ratio_51e478f5f866
import Theorems.hex_d3.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_intCast_d9a03a96e525


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
theorem _root_.solution (c : (k : Unit) → PBlk 2 k) (z : (Σ _ : Unit, Fin 2) → ℂ)
    (hc : z ⟨(), c ()⟩ ≠ 0) {r : Ω} (hr : r ∈ chartRing ℤ (segreCoord yLine) c) :
    ∃ v, IsValueAt yLine r z v := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c', rfl⟩ := hx
    refine ⟨z ⟨(), c' ()⟩ / z ⟨(), c ()⟩, ?_⟩
    have e1 : segreCoord yLine c' = yLine ⟨(), c' ()⟩ := by simp [segreCoord]
    have e2 : segreCoord yLine c = yLine ⟨(), c ()⟩ := by simp [segreCoord]
    show IsValueAt yLine (segreCoord yLine c' / segreCoord yLine c) z _
    rw [e1, e2]
    exact isValueAt_ratio z (c' ()) (c ()) hc
  | algebraMap a => exact ⟨a, by simpa using isValueAt_intCast z a⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, isValueAt_add hv hw⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v * w, isValueAt_mul hv hw⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
