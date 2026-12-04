-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Split.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:34.776595+00:00
-- url     : https://prove2.me/submissions/23468d52-785c-4241-bca8-3937e8048a4c

import Mathlib
import Definitions.hex_47.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegrandEqOnPiece
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_8e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearIntegralCompactOpen
import Definitions.hex_13.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDet
import Definitions.hex_ec.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearUnimodularHaar
import Definitions.hex_9f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IwasawaDecompositionUpperTriangular
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_1d.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Split
set_option hygiene false in
local notation "𝟙" => (1 : Matrix (Fin n) (Fin n) k)
set_option hygiene false in
local notation "𝟘" => (0 : Matrix (Fin n) (Fin n) k)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {O : Subring k} {ϖ : kˣ}
  {nrm : AbsoluteValue k ℝ} {q n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThK.Dbl.Split
theorem _root_.solution (J : GL (Fin n) k) {p J₂ : GL (Fin n ⊕ Fin n) k} (hJ : J₂.1 = fromBlocks J.1 0 0 (-J.1)) {t : GL (Fin n) k}
    (h : p.1 * fromRows 𝟙 𝟙 = fromRows 𝟙 𝟙 * t.1) : ∃ t' : GL (Fin n) k,
      (J₂⁻¹).1 * (p⁻¹).1ᵀ * J₂.1 * fromRows 𝟙 𝟙 = fromRows 𝟙 𝟙 * t'.1 ∧
        GeneralLinearGroup.det t' = GeneralLinearGroup.det t * (GeneralLinearGroup.det p)⁻¹ := by
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D, p.1 = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  rw [e, fromBlocks_mul_fromRows, fromRows_mul] at h
  simp only [Matrix.mul_one, Matrix.one_mul, fromRows_ext_iff] at h
  have hA : A = t.1 - B := eq_sub_of_add_eq h.1
  have hC : C = t.1 - D := eq_sub_of_add_eq h.2
  have d : p.1.det = t.1.det * (D - B).det := by
    have : p.1 * fromBlocks 𝟙 𝟘 𝟙 𝟙 = fromBlocks 𝟙 𝟘 𝟙 𝟙 * fromBlocks t.1 B 0 (D - B) := by
      simp [e, fromBlocks_multiply, hA, hC]
    simpa [det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] using congrArg det this
  have hs : (D - B)ᵀ.det ≠ 0 := by
    rw [det_transpose]; exact right_ne_zero_of_mul (d.symm.trans_ne (GeneralLinearGroup.det_ne_zero p))
  let s := GeneralLinearGroup.mkOfDetNeZero _ hs
  have k1 : p.1ᵀ * fromRows 𝟙 (-𝟙) = fromRows 𝟙 (-𝟙) * s.1 := by
    rw [e, fromBlocks_transpose, fromBlocks_mul_fromRows, fromRows_mul, hA, hC]
    change _ = fromRows (𝟙 * (D - B)ᵀ) (-𝟙 * (D - B)ᵀ)
    congr 1 <;> simp [transpose_sub] <;> abel
  have k2 : (p⁻¹).1ᵀ * fromRows 𝟙 (-𝟙) = fromRows 𝟙 (-𝟙) * (s⁻¹).1 := by
    have := congrArg (fun x => (p⁻¹).1ᵀ * x * (s⁻¹).1) k1
    simp only [← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul] at this
    rw [this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have k3 : J₂.1 * fromRows 𝟙 𝟙 = fromRows 𝟙 (-𝟙) * J.1 := by rw [hJ, fromBlocks_mul_fromRows, fromRows_mul]; simp
  refine ⟨J⁻¹ * s⁻¹ * J, ?_, Units.ext ?_⟩
  · rw [Matrix.mul_assoc, k3, ← Matrix.mul_assoc, Matrix.mul_assoc (J₂⁻¹).1, k2, Units.val_mul, Units.val_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 2
    have := congrArg (fun x => (J₂⁻¹).1 * x * (J⁻¹).1) k3
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
    rw [this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have := GeneralLinearGroup.det_ne_zero t
    have := GeneralLinearGroup.det_ne_zero J
    rw [det_transpose] at hs
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply, d]
    rw [show s.1.det = (D - B).det from det_transpose _]
    field_simp
end GlobalTheory.ThK.Dbl.Split
