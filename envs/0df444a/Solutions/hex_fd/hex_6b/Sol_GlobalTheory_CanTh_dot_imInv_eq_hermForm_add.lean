-- Prove2me | solution 1 for GlobalTheory.CanTh.dot_imInv_eq_hermForm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:59:26.804364+00:00
-- url     : https://prove2.me/submissions/a04bed4c-6306-4c91-8d06-75ba4affb020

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
import Theorems.hex_00.hex_1b.Thm_GlobalTheory_CanTh_imInv_mul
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
theorem _root_.solution (hp : (τ.map Complex.im).PosDef) (u v : Fin g → ℝ)
    (ζ : Fin g → ℂ) :
    ζ ⬝ᵥ imInv τ *ᵥ ((fun i => (v i : ℂ)) + τ *ᵥ fun i => (u i : ℂ)) =
      hermForm (imInv τ) ζ ((fun i => (v i : ℂ)) + τ *ᵥ fun i => (u i : ℂ)) +
        2 * I * (ζ ⬝ᵥ fun i => (u i : ℂ)) := by
  have e : ((fun i => (v i : ℂ)) + τ *ᵥ fun i => (u i : ℂ)) =
      star ((fun i => (v i : ℂ)) + τ *ᵥ fun i => (u i : ℂ)) +
        (2 * I) • ((τ.map Complex.im).map fun x : ℝ => (x : ℂ)) *ᵥ fun i => (u i : ℂ) := by
    funext i
    apply Complex.ext
    · simp [mulVec, dotProduct]
    · simp [mulVec, dotProduct]
      ring
  conv_lhs => rw [e]
  rw [mulVec_add, dotProduct_add, mulVec_smul, mulVec_mulVec, imInv_mul hp, one_mulVec,
    dotProduct_smul, smul_eq_mul, hermForm]
end GlobalTheory.CanTh
