-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Split.zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:38.499193+00:00
-- url     : https://prove2.me/submissions/8ee3d303-10b6-4e75-8678-2c8751bf59ee

import Mathlib
import Definitions.hex_47.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegrandEqOnPiece
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_8e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearIntegralCompactOpen
import Definitions.hex_13.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDet
import Definitions.hex_ec.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearUnimodularHaar
import Definitions.hex_9f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IwasawaDecompositionUpperTriangular
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
import Theorems.hex_ec.hex_1b.Thm_GlobalTheory_CompanionTheory_QLDet_mem_GLint_iff
import Theorems.hex_be.hex_4c.Thm_GlobalTheory_CompanionTheory_QL_NormalisedValue_main
import Theorems.hex_6b.hex_37.Thm_GlobalTheory_CompanionTheory_ZetaSph_zeta_spherical
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_1d.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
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
import Theorems.hex_43.hex_ca.Thm_UpperTheory_Reformulated_B_SphericalZetaCosets_zeta_spherical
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
namespace GlobalTheory.ThK.Dbl.Split
theorem _root_.solution (h : LF O (ϖ : k) nrm q) {A : kˣ →* ℂ} (hA : ∀ u : kˣ, nrm u = 1 → A u = 1)
    (hb : ∀ i < n, ‖A ϖ‖ * (q : ℝ) ^ i < 1) (κ : Measure (GL (Fin n) k)) [hκ : κ.IsMulLeftInvariant]
    (h1 : κ (GLint O n : Set (GL (Fin n) k)) = 1) :
    IntegrableOn (fun g => A (GeneralLinearGroup.det g)) (Mint O n) κ ∧
      ∫ g in Mint O n, A (GeneralLinearGroup.det g) ∂κ = ∏ i ∈ Finset.range n, (1 - A ϖ * (q : ℂ) ^ i)⁻¹ := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans (GlobalTheory.CompanionTheory.QL.NormalisedValue.main h).1
  have hϖ : A ϖ ≠ 0 := left_ne_zero_of_mul_eq_one (b := A ϖ⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
  let a : Fin n → ℝ := fun i => ((n : ℝ) - 1) / 2 - (i : ℕ)
  have e : ∀ i : Fin n, (q : ℝ) ^ a i * (q : ℝ) ^ (((n : ℝ) - 1) / 2 - 0) = (q : ℝ) ^ (n - 1 - i : ℕ) := fun i => by
    have := i.2
    rw [← Real.rpow_add hq, ← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    congr 1; simp only [a]; push_cast; ring
  have := GlobalTheory.CompanionTheory.ZetaSph.zeta_spherical h (fun i x => if hx : x = 0 then 0 else A (Units.mk0 x hx) * (nrm x ^ (-a i) : ℝ))
    (fun i => A ϖ * ((q : ℝ) ^ a i : ℝ)) ⟨fun i => mul_ne_zero hϖ
      (by exact_mod_cast (Real.rpow_pos_of_pos hq _).ne'), fun i x m hx => ?_⟩ (fun g => A (GeneralLinearGroup.det g))
    (fun b hb κ hκ => ?_) κ hκ h1 0 fun i => ?_
  · simp only [Real.rpow_zero, Complex.ofReal_one, mul_one] at this
    refine ⟨this.1, this.2.trans ?_⟩
    rw [← Finset.prod_range_reflect, ← Fin.prod_univ_eq_prod_range fun i => (1 - A ϖ * (q : ℂ) ^ (n - 1 - i))⁻¹]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Complex.ofReal_mul, e]; simp
  · have h0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at hx; exact (zpow_pos hq _).ne hx
    have : A (Units.mk0 x h0 * (ϖ ^ m)⁻¹) = 1 := hA _ (by
      simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul, map_inv₀,
        map_zpow₀, hx, h.nrm_pi, _root_.inv_zpow', ne_eq]
      exact mul_inv_cancel₀ (zpow_pos hq _).ne')
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one₀ (zpow_ne_zero _ hϖ)] at this
    beta_reduce
    rw [dif_neg h0, this, mul_zpow, hx, ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq.le,
      ← Real.rpow_mul hq.le]
    congr 3; push_cast; ring
  · have hd : b.1.det = ∏ i, b.1 i i := det_of_upperTriangular hb
    have h0 : ∀ i, b.1 i i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 (hd.symm.trans_ne b.det_ne_zero) i (Finset.mem_univ _)
    have : GeneralLinearGroup.det b = ∏ i, Units.mk0 _ (h0 i) := Units.ext (by simp [hd])
    beta_reduce
    rw [map_mul, map_mul, hA (GeneralLinearGroup.det κ) ((GlobalTheory.CompanionTheory.QLDet.mem_GLint_iff h n κ).1 hκ).2, mul_one, this, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dif_neg (h0 i), mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (nrm.pos (h0 i))]
    simp [a]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _), mul_assoc, e]
    exact hb _ (by have := i.2; omega)
end GlobalTheory.ThK.Dbl.Split
