-- Prove2me | solution 1 for GlobalTheory.AnisoMean.exists_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:32:19.621605+00:00
-- url     : https://prove2.me/submissions/b8c9f582-b783-4177-8f5a-33c7e05812b9

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Theorems.hex_1e.hex_81.Thm_GlobalTheory_AnisoMean_trace_mul_single
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AnisoMean
variable {D : D7}
end GlobalTheory.AnisoMean
namespace GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Res
variable {V V' W : HSp D} {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
  {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E} {μ : Measure (Mx D W.rank r)} {𝓨 : Set (Mx D W.rank r)}
end Res
end GlobalTheory.AnisoMean
namespace GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
local notation "𝕚⟨" M "⟩" => (Matrix.map M (incA D) : Matrix _ _ (AE D))
private theorem conjTranspose_single_sub_single_star {r : ℕ} (i j : Fin r) (a : D.host.E) :
    (Matrix.single j i a - Matrix.single i j (star a))ᴴ = -(Matrix.single j i a - Matrix.single i j (star a)) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_star, neg_sub]
end GlobalTheory.AnisoMean
namespace GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
end GlobalTheory.AnisoMean
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
local notation "𝕚⟨" M "⟩" => (Matrix.map M (incA D) : Matrix _ _ (AE D))
namespace GlobalTheory.AnisoMean
theorem _root_.solution {r : ℕ} (M : Matrix (Fin r) (Fin r) D.host.E) (hM : Mᴴ = M) (h0 : M ≠ 0) :
    ∃ S₀ : Matrix (Fin r) (Fin r) D.host.E, S₀ᴴ = -S₀ ∧
      Algebra.trace D.host.F D.host.E (D.host.xi0 * (M * S₀).trace) ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Matrix.ext h)
  have hx : star D.host.xi0 = -D.host.xi0 := GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg D
  set t := (D.host.xi0 * M i j)⁻¹ with ht
  refine ⟨Matrix.single j i t - Matrix.single i j (star t), ?_, ?_⟩
  · exact conjTranspose_single_sub_single_star i j t
  · have hMji : M j i = star (M i j) := by
      have := congrFun (congrFun hM j) i
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_single, trace_mul_single, hMji]
    have h1 : D.host.xi0 * (M i j * t) = 1 := by
      rw [ht, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D) hij)]
    have h2 : D.host.xi0 * (star (M i j) * star t) = -1 := by
      have := congrArg star h1
      rw [star_mul, star_mul, hx, star_one] at this
      linear_combination -this
    rw [mul_sub, h1, h2, sub_neg_eq_add, show (1 : D.host.E) + 1 = algebraMap D.host.F D.host.E 2 by
      rw [map_ofNat]; norm_num, Algebra.trace_algebraMap, D.sp.cm.deg2]
    norm_num
end GlobalTheory.AnisoMean
