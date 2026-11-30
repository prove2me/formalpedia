-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlg_proof_423e3e86fe1e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:47.202573+00:00
-- url     : https://prove2.me/submissions/c80cd584-dab9-4b20-b4a6-0be2e8d3c62d

import Mathlib
import Definitions.hex_ed.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockRatioAlg
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Theorems.hex_85.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_mCoordIdeal_comp_v_a7e243d7026e
import Theorems.hex_16.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_algebraMap_int_injective_ba24ede998f1
import Theorems.hex_3e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_homogN_8a5ce68c9297
import Theorems.hex_81.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_aeval_homogN_fa2ddce604a5
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9c.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_mConeMap_of_isMultiHomog_42bb4e513f85
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_18.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_algebraMap_injective_3841fd1427ce
import Theorems.hex_1f.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_mCoordIdeal_ratioPt_f0fad8b56985
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_4b.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionHorizontal_isMultiHomog_rename_9fe74e305f65
import Theorems.hex_bd.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionHorizontal_proof_31ee685b3cb6
import Theorems.hex_1e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_X_cf870dae9c4f
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_pow_d8f8cabc5022
import Theorems.hex_5b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_sum_1728fea52f29
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open BlockRatioAlgebraic CoordinateConeArithVar
namespace GroundTheory.Heights₂.Heights.Inter
namespace BlockRatioAlg
theorem _root_.solution : BlockRatioAlg.Statement := by
  classical
  intro K _ ι _ K' _ ι' _ κ v P' n hv hP' hP q c hqc hc
  obtain ⟨Ω, _, y', hy', hbir⟩ := HilbertSamuel.BirationalModelExists.proof K' ι' P' (n + 1) hP'

  choose c' hc' using hP'.2.1.2.2
  have hy'c : ∀ k', y' ⟨k', c' k'⟩ ≠ 0 := fun k' h0 ↦ hc' k' (by
    rw [← hy', mCoordIdeal, RingHom.mem_ker, mConeMap, aeval_X, h0, C_0, zero_mul])
  obtain ⟨_, ⟨hprime', -, -⟩, hhor', hdim'⟩ := hP'
  have hZ : Function.Injective (algebraMap ℤ Ω) := algebraMap_int_injective y' (hy' ▸ hhor')

  have hΩ : Algebra.trdeg ℤ Ω = n := by
    have htr := ConeTrdeg.proof K' ι' Ω y' hbir (fun k ↦ ⟨c' k, hy'c k⟩) (hy' ▸ hhor')
    rw [hy'] at htr
    have := hprime'
    have hA := IntDomainDim.proof (MRing ι' ⧸ P') (CoordinateConeArithVar.algebraMap_injective P' hhor')
    rw [hdim', htr, map_add, map_natCast] at hA
    have hA' : ((n + 1 + Fintype.card K' : ℕ) : ℕ∞) =
        Cardinal.toENat (Algebra.trdeg ℤ Ω) + Fintype.card K' + 1 := by exact_mod_cast hA
    obtain ⟨t, ht⟩ : ∃ t : ℕ, Cardinal.toENat (Algebra.trdeg ℤ Ω) = t := by
      refine ENat.ne_top_iff_exists.mp (fun htop ↦ ?_) |>.imp fun _ h ↦ h.symm
      rw [htop] at hA'
      simp at hA'
    rw [ht] at hA'
    have : n + 1 + Fintype.card K' = t + Fintype.card K' + 1 := by exact_mod_cast hA'
    rw [Cardinal.toENat_eq_natCast] at ht
    rw [ht]
    congr 1
    omega

  set y : (Σ k, ι k) → Ω := fun p ↦ y' (v p) with hydef
  have hyP : mCoordIdeal y = imageZ v P' := by rw [← hy']; exact mCoordIdeal_comp_v hv y'
  choose c0 hc0 using hP.2.1.2.2
  have hy0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0 := fun k h0 ↦ hc0 k (by
    rw [← hyP, mCoordIdeal, RingHom.mem_ker, mConeMap, aeval_X, h0, C_0, zero_mul])
  set A : Subalgebra ℤ Ω := Algebra.adjoin ℤ (Set.range (ratioPt y c0)) with hAdef
  have hZA : Function.Injective (algebraMap ℤ A) := fun a b h ↦ hZ (congrArg Subtype.val h)
  have : FaithfulSMul ℤ A := (faithfulSMul_iff_algebraMap_injective ℤ A).mpr hZA
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).mpr Subtype.val_injective
  have : FaithfulSMul A (MvPolynomial K A) :=
    (faithfulSMul_iff_algebraMap_injective A (MvPolynomial K A)).mpr (C_injective _ _)

  let Ψ : MRing ι →ₐ[ℤ] MvPolynomial K A :=
    aeval fun p ↦ C ⟨ratioPt y c0 p, Algebra.subset_adjoin ⟨p, rfl⟩⟩ * X p.1
  have hΨ : ∀ f, MvPolynomial.map (algebraMap A Ω) (Ψ f) = mConeMap (ratioPt y c0) f := by
    intro f
    have e : ((MvPolynomial.map (algebraMap A Ω)).comp (Ψ : MRing ι →+* MvPolynomial K A)) =
        (mConeMap (ratioPt y c0) : MRing ι →+* MvPolynomial K Ω) := by
      refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun p ↦ ?_)
      · simp [Ψ, mConeMap]
      · simp [Ψ, mConeMap]
    exact RingHom.congr_fun e f
  have hker : RingHom.ker Ψ = imageZ v P' := by
    ext f
    rw [RingHom.mem_ker, ← hyP, mCoordIdeal_ratioPt y c0 hy0, mCoordIdeal, RingHom.mem_ker, ← hΨ]
    exact (map_eq_zero_iff _ (MvPolynomial.map_injective _ Subtype.val_injective)).symm
  obtain ⟨_, ⟨hprime, -, -⟩, hhor, hdim⟩ := hP
  rw [← hker] at hprime hhor hdim
  have := hprime
  have hB := IntDomainDim.proof (MRing ι ⧸ RingHom.ker Ψ)
    (CoordinateConeArithVar.algebraMap_injective _ hhor)
  rw [hdim] at hB
  have hB' : Cardinal.toENat (Algebra.trdeg ℤ (MRing ι ⧸ RingHom.ker Ψ)) = (n + Fintype.card K : ℕ) := by
    have : ((n + 1 + Fintype.card K : ℕ) : ℕ∞) =
        Cardinal.toENat (Algebra.trdeg ℤ (MRing ι ⧸ RingHom.ker Ψ)) + 1 := by exact_mod_cast hB
    obtain ⟨t, ht⟩ : ∃ t : ℕ, Cardinal.toENat (Algebra.trdeg ℤ (MRing ι ⧸ RingHom.ker Ψ)) = t := by
      refine ENat.ne_top_iff_exists.mp (fun htop ↦ ?_) |>.imp fun _ h ↦ h.symm
      rw [htop] at this
      simp at this
    rw [ht] at this ⊢
    have : n + 1 + Fintype.card K = t + 1 := by exact_mod_cast this
    congr 1
    omega
  rw [Cardinal.toENat_eq_natCast] at hB'
  have hle : Algebra.trdeg ℤ (MRing ι ⧸ RingHom.ker Ψ) ≤ Algebra.trdeg ℤ (MvPolynomial K A) :=
    trdeg_le_of_injective (Ideal.kerLiftAlg Ψ) (Ideal.kerLiftAlg_injective Ψ)
  rw [← trdeg_add_eq ℤ A (A := MvPolynomial K A), MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
    Cardinal.mk_fintype, hB'] at hle

  have hsum := trdeg_add_eq ℤ A (A := Ω)
  rw [hΩ] at hsum
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1
    ((le_self_add.trans hsum.le).trans_lt (Cardinal.natCast_lt_aleph0 (n := n)))
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1
    ((le_add_self.trans hsum.le).trans_lt (Cardinal.natCast_lt_aleph0 (n := n)))
  rw [ha, hb] at hsum
  rw [ha] at hle
  have h1 : a + b = n := by exact_mod_cast hsum
  have h2 : n + Fintype.card K ≤ a + Fintype.card K := by exact_mod_cast hle
  have hb0 : Algebra.trdeg A Ω = 0 := by rw [hb]; norm_cast; omega
  have : Algebra.IsAlgebraic A Ω := trdeg_eq_zero_iff.mp hb0

  have hyc : y' c ≠ 0 := fun h0 ↦ hc (by
    rw [← hy', mCoordIdeal, RingHom.mem_ker, mConeMap, aeval_X, h0, C_0, zero_mul])
  obtain ⟨p, hp0, hpr⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) (y' q / y' c)
  have hF : ∀ j : ℕ, ∃ F : MRing ι, aeval (ratioPt y c0) F = (p.coeff j : Ω) := by
    intro j
    have hmem : (p.coeff j : Ω) ∈ Algebra.adjoin ℤ (Set.range (ratioPt y c0)) := (p.coeff j).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    obtain ⟨F, hF⟩ := hmem
    exact ⟨F, hF⟩
  choose F hF using hF
  set m := p.natDegree with hm
  set N := ∑ j ∈ Finset.range (m + 1), (F j).totalDegree with hN
  have hNle : ∀ j : Fin (m + 1), (F j).totalDegree ≤ N := fun j ↦
    Finset.single_le_sum (f := fun j ↦ (F j).totalDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 j.2)
  set D := (∏ p : Σ k, ι k, y ⟨p.1, c0 p.1⟩) ^ N with hD
  have hD0 : D ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun p _ ↦ hy0 p.1)
  have hval : ∀ j : Fin (m + 1), aeval y (homogN c0 N (F j)) = D * (p.coeff j : Ω) := by
    intro j
    rw [aeval_homogN c0 N (F j) (hNle j) y hy0, ← hF]
    rfl
  have hdeg := fun j : Fin (m + 1) ↦ isMultiHomog_homogN c0 N (F j) (hNle j)
  refine ⟨m, fun j ↦ homogN c0 N (F j), _, hdeg, ?_, ?_⟩
  ·
    rw [← hyP]
    intro hmem
    rw [mCoordIdeal, RingHom.mem_ker, ConeTrdeg.mConeMap_of_isMultiHomog y (hdeg _)] at hmem
    have hX : (∏ k, (X k : MvPolynomial K Ω) ^ (∑ p : Σ k, ι k, N • (Pi.single p.1 1 : K → ℕ)) k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ ↦ pow_ne_zero _ (X_ne_zero k)
    have h0 := (mul_eq_zero.1 hmem).resolve_right hX
    rw [C_eq_zero, hval] at h0
    have hlc : (p.coeff m : Ω) ≠ 0 := fun h ↦
      (Polynomial.leadingCoeff_ne_zero.2 hp0) (Subtype.ext h)
    exact mul_ne_zero hD0 hlc h0
  ·
    have hG : IsMultiHomog (∑ j : Fin (m + 1), rename v (homogN c0 N (F j)) * X q ^ (j : ℕ) *
        X c ^ (m - j : ℕ)) (Function.extend κ (∑ p : Σ k, ι k, N • (Pi.single p.1 1 : K → ℕ)) 0 +
          m • (Pi.single q.1 1 : K' → ℕ)) := by
      refine AvoidRing.isMultiHomog_sum _ _ fun j _ ↦ ?_
      have h1 := AvoidRing.isMultiHomog_mul (AvoidRing.isMultiHomog_mul
        (ArithmeticIntersectionHorizontal.isMultiHomog_rename hv (hdeg j))
        (AvoidRing.isMultiHomog_pow (AvoidRing.isMultiHomog_X (R := ℤ) (ι := ι') q.1 q.2) (j : ℕ)))
        (AvoidRing.isMultiHomog_pow (AvoidRing.isMultiHomog_X (R := ℤ) (ι := ι') c.1 c.2) (m - j : ℕ))
      rw [show (Pi.single c.1 1 : K' → ℕ) = Pi.single q.1 1 by rw [hqc]] at h1
      rwa [add_assoc, ← add_smul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)] at h1
    rw [← hy', mCoordIdeal, RingHom.mem_ker, ConeTrdeg.mConeMap_of_isMultiHomog y' hG]
    suffices h : aeval y' (∑ j : Fin (m + 1), rename v (homogN c0 N (F j)) * X q ^ (j : ℕ) *
        X c ^ (m - j : ℕ)) = 0 by rw [h, C_0, zero_mul]
    have hpr' : ∑ j ∈ Finset.range (m + 1), (p.coeff j : Ω) * (y' q / y' c) ^ j = 0 := by
      rw [← hpr, Polynomial.aeval_eq_sum_range]
      rfl
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (p.coeff j : Ω) * (y' q / y' c) ^ j)] at hpr'
    have e : ∀ j : Fin (m + 1), aeval y' (rename v (homogN c0 N (F j)) * X q ^ (j : ℕ) * X c ^ (m - j : ℕ)) =
        D * y' c ^ m * ((p.coeff j : Ω) * (y' q / y' c) ^ (j : ℕ)) := by
      intro j
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
      rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_rename]
      have hv' : aeval (y' ∘ v) (homogN c0 N (F j)) = D * (p.coeff j : Ω) := hval j
      rw [hv', div_pow, show y' c ^ m = y' c ^ (j : ℕ) * y' c ^ (m - j : ℕ) by
        rw [← pow_add, Nat.add_sub_cancel' hj]]
      field_simp
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ e j, ← Finset.mul_sum, hpr', mul_zero]
end BlockRatioAlg
end GroundTheory.Heights₂.Heights.Inter
