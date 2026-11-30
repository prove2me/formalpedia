-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_d01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:00:29.266997+00:00
-- url     : https://prove2.me/submissions/637306e7-8749-41c0-b3da-c4c801bd77cb

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [SMulCommClass ℝ ℂ W]
  {f : V → W} {U : Set V} {p v : X → V} {s : Set X}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hp : ContDiffOn ℝ ∞ p s)
    (hm : MapsTo p s U) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x => d01 f (p x) (v x)) s := by
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f (p x)) s :=
    (hf.fderiv_of_isOpen hU (by simp)).comp hp hm
  unfold d01
  exact ((hd.clm_apply hv).add ((hd.clm_apply (hv.const_smul _)).const_smul _)).const_smul _
end GlobalTheory.SuperconnSmooth
