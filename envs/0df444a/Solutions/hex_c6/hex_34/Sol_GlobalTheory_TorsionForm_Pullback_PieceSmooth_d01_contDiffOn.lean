-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.PieceSmooth.d01_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:40.953334+00:00
-- url     : https://prove2.me/submissions/bfdcd4f0-425e-4244-9f96-391b62436f0e

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmoothStatement
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmoothStatement
import Definitions.hex_bc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.PieceSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Pullback.PieceSmooth
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set (Pt E g)} (hU : IsOpen U) {f : Pt E g → W} (hf : ContDiffOn ℝ ∞ f U)
    {w : Pt E g → Pt E g} (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun Q => d01 f Q (w Q)) U := by
  have hd : ContDiffOn ℝ ∞ (fun Q => fderiv ℝ f Q) U := hf.fderiv_of_isOpen hU (by simp)
  unfold d01
  exact ((hd.clm_apply hw).add ((hd.clm_apply (hw.const_smul Complex.I)).const_smul Complex.I)).const_smul _
end GlobalTheory.TorsionForm.Pullback.PieceSmooth
