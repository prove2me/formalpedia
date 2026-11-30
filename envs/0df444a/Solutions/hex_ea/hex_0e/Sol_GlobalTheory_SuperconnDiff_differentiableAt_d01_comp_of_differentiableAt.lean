-- Prove2me | solution 1 for GlobalTheory.SuperconnDiff.differentiableAt_d01_comp_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:35.138455+00:00
-- url     : https://prove2.me/submissions/1ff740e3-2915-4ab7-a53c-4c361143f022

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]
namespace GlobalTheory.SuperconnDiff
theorem _root_.solution {f : V → W} {p v : Y → V} {y : Y} (hf : DifferentiableAt ℝ (fderiv ℝ f) (p y))
    (hp : DifferentiableAt ℝ p y) (hv : DifferentiableAt ℝ v y) :
    DifferentiableAt ℝ (fun q => d01 f (p q) (v q)) y := by
  have hc : DifferentiableAt ℝ (fun q => fderiv ℝ f (p q)) y := hf.comp y hp
  unfold d01
  exact ((hc.clm_apply hv).add
    ((hc.clm_apply (hv.const_smul Complex.I)).const_smul Complex.I)).const_smul _
end GlobalTheory.SuperconnDiff
