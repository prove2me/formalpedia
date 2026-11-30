-- Prove2me | solution 1 for GlobalTheory.AdaptedCover.affineHomeo_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:31.56909+00:00
-- url     : https://prove2.me/submissions/37548ec9-655b-4106-b7c2-52d264310016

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
    AnalyticOnNhd ℂ (affineHomeo c ε hε) Set.univ := by
  intro z _
  show AnalyticAt ℂ (fun z => ((ε : ℂ)⁻¹) • (z - c)) z
  fun_prop
end GlobalTheory.AdaptedCover
