-- Prove2me | solution 1 for GlobalTheory.isAmpleLB_of_forall_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:46:32.244119+00:00
-- url     : https://prove2.me/submissions/e067a2c5-f5b2-4d4b-a7ce-21068dfff9ec

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] (hL : L.IsLB)
    (h : ∀ (x : X) (U : X.Opens), x ∈ U → ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, x ∈ nonzeroLocus s ∧ nonzeroLocus s ≤ U) :
    IsAmpleLB L := by
  refine ⟨hL, inferInstance, fun x => ?_⟩
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  obtain ⟨n, hn, s, hs, hle⟩ := h x W hx
  have ha := isAffineOpen_nonzeroLocus_inf (isLB_lbPow hL n) s hW
  rw [inf_eq_left.2 hle] at ha
  exact ⟨n, hn, s, hs, ha⟩
end GlobalTheory
