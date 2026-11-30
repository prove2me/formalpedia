-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_proof_f4a4a551e622
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:42:03.691909+00:00
-- url     : https://prove2.me/submissions/768c15eb-1c3a-460c-8ba7-70712a640a14

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
import Theorems.hex_df.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_padicValRat_nonneg_of_mem_155d10bf037c
import Theorems.hex_5d.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_inv_natCast_mem_02e5e9b6c5bc
import Theorems.hex_c3.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_isIntegral_of_le_range_26bc390f229e
import Theorems.hex_e4.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_d0.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9d.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_dehom_64a79d99dae7
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open DehomCharpolyForms DehomNormPIntegral
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace DehomNormPIntegral
theorem _root_.solution : DehomNormPIntegral.Statement := by
  intro Ω _ _ D l P _ hP hgen p hp M hM j m u hu c hchom hcp μ
  classical
  have := Fact.mk hp
  have hl := ne_zero_of_generic hgen
  set n := Module.finrank P Ω with hn
  set f := LinearMap.charpoly (Algebra.lmul P Ω u) with hf

  have h0 : algebraMap P Ω (f.coeff 0) = aeval (fun i => l i / l j) (c n) := by
    have := congrArg (fun g => Polynomial.coeff g 0) hcp
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at this
    rw [this, Finset.sum_eq_single n]
    · simp
    · intro b hb hbn
      have : b < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hbn
      rw [if_neg (by omega)]
    · intro h
      simp at h

  have hdet := LinearMap.det_eq_sign_charpoly_coeff (Algebra.lmul P Ω u)
  rw [← Algebra.norm_apply, ← hf] at hdet
  have hc0 : f.coeff 0 = (-1) ^ n * Algebra.norm P u := by
    rw [hdet, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

  let V := (Rat.padicValuation p).valuationSubring
  let σ := {i // i ≠ j}
  have hmemP : ∀ i, l i / l j ∈ P := fun i => hP ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, j, hl j, rfl⟩
  let tP : σ → P := fun i => ⟨l i / l j, hmemP i⟩
  let ω : σ → Ω := fun i => l i / l j
  let _ : Algebra (MvPolynomial σ V) (MvPolynomial σ ℚ) := MvPolynomial.algebraMvPolynomial
  let ψP : MvPolynomial σ V →+* P :=
    (aeval tP : MvPolynomial σ ℚ →ₐ[ℚ] P).toRingHom.comp (algebraMap (MvPolynomial σ V) (MvPolynomial σ ℚ))
  let _ : Algebra (MvPolynomial σ V) P := ψP.toAlgebra
  let _ : Algebra (MvPolynomial σ V) Ω := (P.val.toRingHom.comp ψP).toAlgebra
  have _ : IsScalarTower (MvPolynomial σ V) P Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fA : MvPolynomial σ ℚ →ₐ[MvPolynomial σ V] Ω :=
    { (aeval ω : MvPolynomial σ ℚ →ₐ[ℚ] Ω).toRingHom with
      commutes' := fun r => by
        show aeval ω _ = P.val (aeval tP _)
        exact (DFunLike.congr_fun (comp_aeval (f := tP) P.val) _).symm }
  have hfA : ∀ G, fA G = aeval ω G := fun _ => rfl
  have hinj : Function.Injective fA := by
    intro a b hab
    exact injective_chart hgen j (by rw [← hfA, ← hfA]; exact hab)
  have halg : ∀ r, algebraMap (MvPolynomial σ V) Ω r =
      aeval ω (map (algebraMap V ℚ) r) := fun r => ((fA.commutes r).symm.trans (hfA _)).trans rfl

  have hB : ∀ b ∈ Algebra.adjoin ℤ (insert ((M : Ω)⁻¹) (Set.range fun i => l i / l j)),
      ∃ r, algebraMap (MvPolynomial σ V) Ω r = b := by
    intro b hb
    have hle : Algebra.adjoin ℤ (insert ((M : Ω)⁻¹) (Set.range fun i => l i / l j)) ≤
        ((Algebra.ofId (MvPolynomial σ V) Ω).range).restrictScalars ℤ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · refine ⟨C ⟨(M : ℚ)⁻¹, inv_natCast_mem hM⟩, ?_⟩
        show algebraMap _ Ω _ = _
        rw [halg]
        simp
      · by_cases h : i = j
        · subst h
          refine ⟨1, ?_⟩
          show algebraMap _ Ω _ = _
          rw [map_one]
          exact (div_self (hl i)).symm
        · refine ⟨X ⟨i, h⟩, ?_⟩
          show algebraMap _ Ω _ = _
          rw [halg]
          simp [ω]
    obtain ⟨r, hr⟩ := hle hb
    exact ⟨r, hr⟩
  have hu' : IsIntegral (MvPolynomial σ V) u := isIntegral_of_le_range _ hB ((mem_integralClosure_iff _ _).mp hu)
  have hN : IsIntegral (MvPolynomial σ V) (algebraMap P Ω (Algebra.norm P u)) :=
    (Algebra.isIntegral_norm P hu').algebraMap
  have hx : IsIntegral (MvPolynomial σ V) (aeval (fun i => l i / l j) (c n)) := by
    rw [← h0, hc0, map_mul, map_pow, map_neg, map_one]
    exact (isIntegral_one.neg.pow n).mul hN

  have hdeh : aeval ω (PullFormsGeneric.dehom j (c n)) = aeval (fun i => l i / l j) (c n) := by
    rw [PullFormsGeneric.aeval_dehom]
    refine congrArg (fun g => aeval g (c n)) (funext fun i => ?_)
    split_ifs with h
    · subst h
      exact (div_self (hl _)).symm
    · rfl
  have hG : IsIntegral (MvPolynomial σ V) (PullFormsGeneric.dehom j (c n)) :=
    (isIntegral_algHom_iff fA hinj).mp (by rw [hfA, hdeh]; exact hx)
  have hGc : ∀ ν, (PullFormsGeneric.dehom j (c n)).coeff ν ∈ V.toSubring := by
    intro ν
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hG ν)
    rw [← hy]
    exact y.2
  exact padicValRat_nonneg_of_mem (coeff_mem_of_dehom_coeff_mem hgen j (hchom) V.toSubring hGc μ)
end DehomNormPIntegral
end GroundTheory.Heights₂.Heights.HilbertSamuel
