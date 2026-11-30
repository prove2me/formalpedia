-- Prove2me | solution 1 for GlobalTheory.AdaptedCover.affineHomeo_symm_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:37.068277+00:00
-- url     : https://prove2.me/submissions/00c01723-1fa3-49d8-81f3-63ea9cb9a031

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.AdaptedCover
noncomputable section
namespace GlobalTheory.AdaptedCover
theorem _root_.solution {e : ℕ} (c : Fin e → ℂ) (ε : ℝ) (hε : ε ≠ 0) :
    AnalyticOnNhd ℂ (affineHomeo c ε hε).symm Set.univ := by
  intro z _
  show AnalyticAt ℂ (fun z => c + (ε : ℂ) • z) z
  fun_prop
end GlobalTheory.AdaptedCover
