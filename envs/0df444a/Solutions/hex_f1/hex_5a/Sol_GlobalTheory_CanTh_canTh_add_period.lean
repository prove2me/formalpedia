-- Prove2me | solution 1 for GlobalTheory.CanTh.canTh_add_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:38:23.03005+00:00
-- url     : https://prove2.me/submissions/818f4202-c9fb-47d3-97cd-a755469f085e

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SetIntegralPowEqZeroOfPosFreqEuclidean
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Theorems.hex_84.hex_f7.Thm_GlobalTheory_CanTh_canTh_translate
import Theorems.hex_81.hex_4e.Thm_GlobalTheory_CanTh_canTh_add_int
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open Complex Matrix Filter Topology ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
variable {g : ℕ}
variable {τ : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CanTh
theorem _root_.solution (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef) (a b : Fin g → ℝ)
    (m n : Fin g → ℤ) {l : Fin g → ℂ} (hl : l = (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ))
    (ζ : Fin g → ℂ) :
    canTh τ a b (ζ + l) = canMult a b m n *
      cexp (π * hermForm (imInv τ) ζ l + π / 2 * hermForm (imInv τ) l l) * canTh τ a b ζ := by
  have h := canTh_translate hs hp a b (fun i => (n i : ℝ)) (fun i => (m i : ℝ)) (y := l)
    (by simpa using hl) ζ
  rw [canTh_add_int] at h
  have e : translConst b (fun i => (n i : ℝ)) (fun i => (m i : ℝ)) *
      cexp (2 * π * I * ((a ⬝ᵥ fun i => (m i : ℝ) : ℝ) : ℂ)) = canMult a b m n := by
    rw [translConst, canMult, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(m ⬝ᵥ n), ?_⟩
    have e1 : (((fun i => (n i : ℝ)) ⬝ᵥ fun i => (m i : ℝ) : ℝ) : ℂ) = ((m ⬝ᵥ n : ℤ) : ℂ) := by
      simp [dotProduct, mul_comm]
    rw [e1, dotProduct_comm _ b, Int.cast_neg]
    ring
  rw [← mul_assoc, e] at h
  rw [mul_right_comm, ← h, mul_right_comm, ← Complex.exp_add]
  simp
end GlobalTheory.CanTh
