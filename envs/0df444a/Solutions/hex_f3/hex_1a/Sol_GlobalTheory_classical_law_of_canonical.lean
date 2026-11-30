-- Prove2me | solution 1 for GlobalTheory.classical_law_of_canonical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:57:06.081005+00:00
-- url     : https://prove2.me/submissions/f9aaae29-ff42-412f-a276-1456206091b5

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Theorems.hex_00.hex_1b.Thm_GlobalTheory_CanTh_imInv_mul
import Theorems.hex_4a.hex_2a.Thm_GlobalTheory_CanTh_isSymm_imInv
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
open GlobalTheory
open Complex Matrix ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CanTh
open scoped Real
variable {g : ℕ}
namespace GlobalTheory
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) {c : ℂ} {f : (Fin g → ℂ) → ℂ} (m n : Fin g → ℤ)
    (z : Fin g → ℂ) {l : Fin g → ℂ} (hl : l = (fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ)))
    (h : f (z + l) = c * cexp (π * hermForm (imInv τ) z l + π / 2 * hermForm (imInv τ) l l) * f z) :
    cexp (-(π / 2 * ((z + l) ⬝ᵥ imInv τ *ᵥ (z + l)))) * f (z + l) =
      c * cexp (-(π * I * ((m ⬝ᵥ n : ℤ) : ℂ))) *
        eC (-((1 : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) *
        (cexp (-(π / 2 * (z ⬝ᵥ imInv τ *ᵥ z))) * f z) := by
  set M := imInv τ with hMdef
  set nC : Fin g → ℂ := fun i => (n i : ℂ) with hnC
  set mC : Fin g → ℂ := fun i => (m i : ℂ) with hmC
  have hMsymm : Mᵀ = M := isSymm_imInv hs
  have hswap : ∀ u v : Fin g → ℂ, u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hMsymm, dotProduct_comm]
  have hY : M *ᵥ (((τ.map Complex.im).map fun x : ℝ => (x : ℂ)) *ᵥ nC) = nC := by
    rw [mulVec_mulVec, imInv_mul hp, one_mulVec]
  have hstar : star l = l - (2 * I) • (((τ.map Complex.im).map fun x : ℝ => (x : ℂ)) *ᵥ nC) := by
    subst hl
    funext i
    simp only [Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.map_apply, star_add, star_sum, Finset.mul_sum]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · simp [hmC]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hnC]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hMstar : M *ᵥ star l = M *ᵥ l - (2 * I) • nC := by
    rw [hstar, mulVec_sub, mulVec_smul, hY]
  have hH1 : hermForm M z l = z ⬝ᵥ M *ᵥ l - 2 * I * (z ⬝ᵥ nC) := by
    unfold hermForm
    rw [hMstar, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hH2 : hermForm M l l = l ⬝ᵥ M *ᵥ l - 2 * I * (l ⬝ᵥ nC) := by
    unfold hermForm
    rw [hMstar, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hquad : (z + l) ⬝ᵥ M *ᵥ (z + l) = z ⬝ᵥ M *ᵥ z + 2 * (z ⬝ᵥ M *ᵥ l) + l ⬝ᵥ M *ᵥ l := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hswap l z]
    ring
  have hln : l ⬝ᵥ nC = ((m ⬝ᵥ n : ℤ) : ℂ) + ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) := by
    rw [hl, add_dotProduct]
    congr 1
    · simp [hmC, hnC, dotProduct]
    · rw [dotProduct_comm]
      rfl
  have hzn : z ⬝ᵥ nC = ofIntVec n ⬝ᵥ z := by
    rw [dotProduct_comm]
    rfl
  have E : -(π / 2 * ((z + l) ⬝ᵥ M *ᵥ (z + l))) +
      (π * hermForm M z l + π / 2 * hermForm M l l) =
      -(π * I * ((m ⬝ᵥ n : ℤ) : ℂ)) +
        2 * π * I * (-((1 : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) +
        -(π / 2 * (z ⬝ᵥ M *ᵥ z)) := by
    rw [hquad, hH1, hH2, hln, hzn]
    push_cast
    ring
  rw [h]
  calc cexp (-(π / 2 * ((z + l) ⬝ᵥ M *ᵥ (z + l)))) *
        (c * cexp (π * hermForm M z l + π / 2 * hermForm M l l) * f z)
      = c * f z * cexp (-(π / 2 * ((z + l) ⬝ᵥ M *ᵥ (z + l))) +
          (π * hermForm M z l + π / 2 * hermForm M l l)) := by
        simp only [Complex.exp_add]
        ring
    _ = c * f z * cexp (-(π * I * ((m ⬝ᵥ n : ℤ) : ℂ)) +
        2 * π * I * (-((1 : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) +
        -(π / 2 * (z ⬝ᵥ M *ᵥ z))) := by rw [E]
    _ = _ := by
        unfold eC
        rw [Complex.exp_add, Complex.exp_add]
        ring
end GlobalTheory
