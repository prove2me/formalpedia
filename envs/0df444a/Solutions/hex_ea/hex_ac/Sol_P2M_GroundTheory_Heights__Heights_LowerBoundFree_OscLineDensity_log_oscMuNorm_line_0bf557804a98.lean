-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_log_oscMuNorm_line_0bf557804a98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:23.895792+00:00
-- url     : https://prove2.me/submissions/19f72562-dd7c-454c-8e88-a89ad35f1c53

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity
import Theorems.hex_b6.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_homog_d6f92aef460c
import Theorems.hex_82.hex_68.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_pos_89f52442b27b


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
theorem _root_.solution (A B : Fin 2 → ℂ) {t : ℂ} (h0 : A 0 + B 0 * t ≠ 0) :
    Real.log (OscLine.oscMuNorm (fun p => A p.2 + B p.2 * t)) =
      OscLine.oscChartPot ((A 1 + B 1 * t) / (A 0 + B 0 * t)) - Real.log ‖A 0 + B 0 * t‖ := by
  have hz : (fun p : (Σ _ : Unit, Fin 2) => A p.2 + B p.2 * t) =
      torusSmul (fun _ : Unit => A 0 + B 0 * t)
        (fun p : (Σ _ : Unit, Fin 2) => ![1, (A 1 + B 1 * t) / (A 0 + B 0 * t)] p.2) := by
    funext p
    obtain ⟨k, i⟩ := p
    simp only [torusSmul]
    fin_cases i
    · simp
    · simp [mul_div_cancel₀ _ h0]
  have hpos : 0 < OscLine.oscMuNorm
      (fun p : (Σ _ : Unit, Fin 2) => ![1, (A 1 + B 1 * t) / (A 0 + B 0 * t)] p.2) :=
    OscLine.oscMuNorm_pos ⟨0, by simp⟩
  rw [hz, OscLine.oscMuNorm_homog _ _ (fun _ => h0)]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  rw [Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr h0)) hpos.ne', Real.log_zpow]
  unfold OscLine.oscChartPot
  push_cast
  ring
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
