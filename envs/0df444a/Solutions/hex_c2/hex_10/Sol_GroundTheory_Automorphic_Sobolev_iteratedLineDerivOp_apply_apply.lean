-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.iteratedLineDerivOp_apply_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:49.276745+00:00
-- url     : https://prove2.me/submissions/31288f08-46b8-4a25-bbc1-bdb94f2c9dfc

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {k : ℕ} (w : Fin k → E) (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∂^{w} u) φ = (-1 : ℂ) ^ k * u (∂^{w ∘ Fin.rev} φ) := by
  induction k generalizing u φ with
  | zero => simp
  | succ k ih =>
    rw [iteratedLineDerivOp_succ_left, TemperedDistribution.lineDerivOp_apply_apply, map_neg, ih,
      iteratedLineDerivOp_succ_right (w ∘ Fin.rev), pow_succ]
    have e1 : Fin.init (w ∘ Fin.rev) = Fin.tail w ∘ Fin.rev := by
      ext j; simp [Fin.init, Fin.tail, Fin.rev_castSucc]
    have e2 : (w ∘ Fin.rev) (Fin.last k) = w 0 := by simp
    rw [e1, e2]
    ring
end GroundTheory.Automorphic.Sobolev
