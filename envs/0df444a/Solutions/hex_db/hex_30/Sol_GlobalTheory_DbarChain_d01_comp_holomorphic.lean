-- Prove2me | solution 1 for GlobalTheory.DbarChain.d01_comp_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:31.729799+00:00
-- url     : https://prove2.me/submissions/5dafb689-02bd-4bc3-a51c-0dca7837720d

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.DbarChain
namespace GlobalTheory.DbarChain
theorem _root_.solution {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (φ : E' → E) (H : E → ℂ) (b v : E')
    (hφ : DifferentiableAt ℂ φ b) (hH : DifferentiableAt ℝ H (φ b)) :
    d01 (fun c => H (φ c)) b v = d01 H (φ b) (fderiv ℂ φ b v) := by
  have hφR : DifferentiableAt ℝ φ b := hφ.restrictScalars ℝ
  have hcomp : fderiv ℝ (fun c => H (φ c)) b = (fderiv ℝ H (φ b)).comp (fderiv ℝ φ b) :=
    fderiv_comp (x := b) (g := H) (f := φ) hH hφR
  have hres : fderiv ℝ φ b = (fderiv ℂ φ b).restrictScalars ℝ := hφ.fderiv_restrictScalars ℝ
  unfold d01
  rw [hcomp, hres]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    map_smul]
end GlobalTheory.DbarChain
