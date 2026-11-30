-- Prove2me | solution 1 for GlobalTheory.QuadricSection.qrefl_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:17.011664+00:00
-- url     : https://prove2.me/submissions/f6517974-a5a9-4fa4-9575-9b5579e8f87a

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


section
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
namespace GlobalTheory.QuadricSection
section general
variable {n : Type} [Fintype n] [DecidableEq n]
open MeasureTheory Matrix in
variable {n : Type} [Fintype n] [DecidableEq n] in
private lemma star_dotProduct_mulVec_of_hermitian {J : Matrix n n ℂ} (hJ : Jᴴ = J) (a b : n → ℂ) :
    star (star a ⬝ᵥ (J *ᵥ b)) = star b ⬝ᵥ (J *ᵥ a) := by
  rw [← star_dotProduct_star, star_mulVec, star_star, hJ, dotProduct_comm, dotProduct_mulVec]
  exact dotProduct_comm _ _
end general
open GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
end GlobalTheory.QuadricSection
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory GlobalTheory.QuadricSection
variable {n : Type} [Fintype n] [DecidableEq n]
open MeasureTheory Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.QuadricSection
namespace _root_.GlobalTheory.QuadricSection
theorem _root_.solution (J : Matrix n n ℂ) (hJ : Jᴴ = J) (x y : n → ℂ)
    (hxy : star x ⬝ᵥ (J *ᵥ x) = star y ⬝ᵥ (J *ᵥ y))
    (hc : _root_.GlobalTheory.QuadricSection.coef J x y ≠ 0) :
    (_root_.GlobalTheory.QuadricSection.qrefl J x y)ᴴ * J * _root_.GlobalTheory.QuadricSection.qrefl J x y = J := by
  set c := _root_.GlobalTheory.QuadricSection.coef J x y with hcdef
  set d := x - y with hd
  set e := star d ᵥ* J with he
  have hstar_e : star e = J *ᵥ d := by rw [he, star_vecMul, hJ, star_star]
  have hq : e ⬝ᵥ d = star d ⬝ᵥ (J *ᵥ d) := by rw [he, dotProduct_mulVec]
  have hsum : c + star c = star d ⬝ᵥ (J *ᵥ d) := by
    have h1 : star c = star x ⬝ᵥ (J *ᵥ d) := by
      rw [hcdef, _root_.GlobalTheory.QuadricSection.coef, star_dotProduct_mulVec_of_hermitian hJ]
    rw [h1, hcdef, _root_.GlobalTheory.QuadricSection.coef, ← hd]
    simp only [hd, star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct]
    linear_combination hxy
  have hcs : star c ≠ 0 := star_ne_zero.mpr hc
  have hJe : J * vecMulVec d e = vecMulVec (J *ᵥ d) e := mul_vecMulVec _ _ _
  have heJ : vecMulVec (J *ᵥ d) (star d) * J = vecMulVec (J *ᵥ d) e := by
    rw [vecMulVec_mul]
  have hVV : vecMulVec (J *ᵥ d) e * vecMulVec d e = (e ⬝ᵥ d) • vecMulVec (J *ᵥ d) e := by
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp [vecMulVec_apply, mul_left_comm]
  have hR : (_root_.GlobalTheory.QuadricSection.qrefl J x y)ᴴ = 1 - (star c)⁻¹ • vecMulVec (J *ᵥ d) (star d) := by
    rw [_root_.GlobalTheory.QuadricSection.qrefl, ← hcdef, ← hd, ← he, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, conjTranspose_vecMulVec, hstar_e, star_inv₀]
  rw [hR, _root_.GlobalTheory.QuadricSection.qrefl, ← hcdef, ← hd, ← he]
  have hexp : (1 - (star c)⁻¹ • vecMulVec (J *ᵥ d) (star d)) * J * (1 - c⁻¹ • vecMulVec d e) =
      J - (c⁻¹ + (star c)⁻¹ - (star c)⁻¹ * c⁻¹ * (e ⬝ᵥ d)) • vecMulVec (J *ᵥ d) e := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, heJ, hJe, hVV,
      smul_smul]
    module
  rw [hexp, hq, ← hsum]
  have hzero : c⁻¹ + (star c)⁻¹ - (star c)⁻¹ * c⁻¹ * (c + star c) = 0 := by
    field_simp
    ring
  rw [hzero, zero_smul, sub_zero]
end _root_.GlobalTheory.QuadricSection
end GlobalTheory.QuadricSection
