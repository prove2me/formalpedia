-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Casimir.differentiableAt_Rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:38:47.614629+00:00
-- url     : https://prove2.me/submissions/266ffb0a-e205-4f4e-84ea-f9eeb83223ae

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_7c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula
import Theorems.hex_fa.hex_a6.Thm_GlobalTheory_CompanionTheory_Casimir_isOpen_GLs
import Theorems.hex_2e.hex_35.Thm_GlobalTheory_CompanionTheory_Casimir_contDiff_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casimir
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.Casimir
theorem _root_.solution {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (X : Mat n) {g : Mat n}
    (hg : g ∈ GLs n) : DifferentiableAt ℝ (Rd X f) g := by
  have h1 := hf.fderiv_of_isOpen (m := 1) isOpen_GLs (by norm_cast)
  have h2 : ContDiffOn ℝ 1 (Rd X f) (GLs n) :=
    h1.clm_apply ((contDiff_mul_right X).contDiffOn.of_le (by norm_cast))
  exact (h2.contDiffAt (isOpen_GLs.mem_nhds hg)).differentiableAt (by norm_num)
end GlobalTheory.CompanionTheory.Casimir
