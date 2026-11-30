-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pot_eq_78f7eb0c7ba9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:13:57.526009+00:00
-- url     : https://prove2.me/submissions/f584dad5-914b-4c99-b196-b797954a2f2d

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_c1.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_h_smul_b1a5ff8b8cfa
import Theorems.hex_2a.hex_96.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_blockNonzero_2116a1505f8b
import Theorems.hex_6b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution {e : ℕ} (L : Fin e → HermLine ι) (j : Fin e) (w : (Σ k, ι k) → ℂ)
    (hw : ∀ k, w ⟨k, jj k⟩ ≠ 0) :
    pot L j w = pot L j (ins jj (nrm jj w)) + ∑ k, ((L j).a k : ℝ) * Real.log ‖w ⟨k, jj k⟩‖ := by
  have he := eq_smul_ins jj w hw
  show Real.log ((L j).h w) = Real.log ((L j).h _) + _
  conv_lhs => rw [he]
  exact log_h_smul (L j) (fun k => w ⟨k, jj k⟩) _ hw (ins_blockNonzero jj _)
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
