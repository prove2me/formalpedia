-- Prove2me | solution 1 for GlobalTheory.NormSum.Minor.applyAt0_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:03:19.503283+00:00
-- url     : https://prove2.me/submissions/34c5ec48-a07c-47c7-8f8e-41dc6bab0548

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
import Theorems.hex_6e.hex_76.Thm_GlobalTheory_NormSum_Minor_polyDeriv_subst
import Theorems.hex_67.hex_6f.Thm_GlobalTheory_NormSum_Minor_applyAt0_eq
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_Jet_polyDeriv_comp_clm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_73.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_contDiff_of_differentiable_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
variable {D : D7} {a d : ℕ}
namespace GlobalTheory.NormSum.Minor
theorem _root_.solution {κ : Type} [Fintype κ] {G : VC D a d → ℂ} (hG : Differentiable ℂ G)
    (A : VC D a d →ₗ[ℂ] VC D a d) (s : GL3Theta.Idx D a d → κ → ℂ) (j : GL3Theta.Idx D a d → κ → GL3Theta.Idx D a d)
    (hA : ∀ l, A (coordV D l) = ∑ k, s l k • coordV D (j l k)) (P : MvPolynomial (GL3Theta.Idx D a d) ℂ) :
    GL3Theta.applyAt0 D P (fun z => G (A z)) = GL3Theta.applyAt0 D
      (MvPolynomial.aeval (fun l => ∑ k, MvPolynomial.C (s l k) * (MvPolynomial.X (j l k) : MvPolynomial _ ℂ)) P) G := by
  have hG' : ContDiff ℂ (⊤ : ℕ∞) G := contDiff_infty.2 fun k => I2.contDiff_of_differentiable_fd hG k
  rw [applyAt0_eq, applyAt0_eq, polyDeriv_subst hG' s j _ (fun l => MvPolynomial.aeval_X _ l)]
  have h := GlobalTheory.Jet.polyDeriv_comp_clm P (coordV D) hG (LinearMap.toContinuousLinearMap A) 0
  rw [map_zero] at h
  refine h.trans ?_
  congr 1
  funext l
  exact hA l
end GlobalTheory.NormSum.Minor
