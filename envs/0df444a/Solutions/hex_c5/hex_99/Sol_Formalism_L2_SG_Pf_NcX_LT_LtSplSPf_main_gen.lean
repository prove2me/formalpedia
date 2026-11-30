-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.LT.LtSplSPf.main_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:37:32.961603+00:00
-- url     : https://prove2.me/submissions/b2f5685c-c447-4af8-b668-00af4361f544

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_fe.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
import Theorems.hex_80.hex_35.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_exists_alpha
import Theorems.hex_7c.hex_e0.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_rep_of
import Theorems.hex_05.hex_db.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_exists_d
import Theorems.hex_ca.hex_55.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_ev_rep
import Theorems.hex_1b.hex_e1.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_ev_alg
import Theorems.hex_ba.hex_d9.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_tens_rep
import Theorems.hex_fa.hex_60.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_sigR_rep
import Theorems.hex_df.hex_60.Thm_Formalism_L2_SG_Pf_NcX_LT_LtSplSPf_u_mul_u
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
namespace Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F] [CharZero E]
    (K : Type) [Field K] [Algebra F K] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x)
    (hmov : ∃ y, σ y ≠ y) (hfin : Module.finrank F E = 2) (hnf : ¬ IsField (K ⊗[F] E)) :
    ∃ π₁ π₂ : K ⊗[F] E →+* K,
      (∀ s, π₁ (sigR K σ s) = π₂ s) ∧ (∀ s, π₂ (sigR K σ s) = π₁ s) ∧
      (∀ c : K, π₁ (algebraMap K (K ⊗[F] E) c) = c ∧ π₂ (algebraMap K (K ⊗[F] E) c) = c) ∧
      (∀ s t, π₁ s = π₁ t → π₂ s = π₂ t → s = t) ∧ (∀ p q : K, ∃ s, π₁ s = p ∧ π₂ s = q) := by
  classical
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have h2K : (2 : K) ≠ 0 := by
    have := (algebraMap F K).injective.ne (two_ne_zero (α := F))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨α, hα0, hσα⟩ := exists_alpha σ hσ hmov
  have hrep := rep_of σ hfin hα0 hσα
  obtain ⟨d, hd⟩ := exists_d σ hrep hσα
  have huu := u_mul_u (K := K) hd
  have hrepS := tens_rep (K := K) hrep
  by_cases hsq : ∃ c : K, c * c = algebraMap F K d
  swap
  · exfalso
    apply hnf
    push Not at hsq
    have : Nontrivial (K ⊗[F] E) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain F K E
        (algebraMap F K).injective (algebraMap F E).injective
    refine ⟨exists_pair_ne _, mul_comm, ?_⟩
    intro s hs
    obtain ⟨a, b, rfl⟩ := hrepS s
    have hN : a * a - b * b * algebraMap F K d ≠ 0 := by
      intro h0
      by_cases hb : b = 0
      · subst hb
        apply hs
        have ha : a = 0 := by simpa using h0
        simp [ha]
      · apply hsq (a / b)
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hb hb)]
        linear_combination h0
    refine ⟨(algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) (-b) * ((1 : K) ⊗ₜ[F] α)) *
      algebraMap K (K ⊗[F] E) (a * a - b * b * algebraMap F K d)⁻¹, ?_⟩
    have hprod : (algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) b * ((1 : K) ⊗ₜ[F] α)) *
        (algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) (-b) * ((1 : K) ⊗ₜ[F] α)) =
        algebraMap K (K ⊗[F] E) (a * a - b * b * algebraMap F K d) := by
      simp only [map_sub, map_mul, map_neg, ← huu]
      ring
    rw [← mul_assoc, hprod, ← map_mul, mul_inv_cancel₀ hN, map_one]
  obtain ⟨c, hc⟩ := hsq
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : algebraMap F K d = 0 := by rw [← hc, mul_zero]
    have hd0 : d = 0 := (algebraMap F K).injective (h0.trans (map_zero _).symm)
    rw [hd0, map_zero] at hd
    exact hα0 (mul_self_eq_zero.1 hd.symm)
  have hα_nr : α ∉ (algebraMap F E).range := by
    intro h
    obtain ⟨f, hf⟩ := RingHom.mem_range.1 h
    have h1 : σ α = α := by rw [← hf, AlgHom.commutes]
    rw [hσα] at h1
    have h2 : (2 : E) * α = 0 := by linear_combination -h1
    exact hα0 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hmin : minpoly F α = X ^ 2 - C d := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_X_pow_sub_C d two_ne_zero) (minpoly.dvd F α ?_) ?_).symm
    · simp [hd, sq]
    · rw [natDegree_X_pow_sub_C]
      have h0 := minpoly.natDegree_pos hint
      have h1 : (minpoly F α).natDegree ≠ 1 := fun h => hα_nr (minpoly.natDegree_eq_one_iff.1 h)
      omega
  have hadj : Algebra.adjoin F {α} = ⊤ := by
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨a, b, rfl⟩ := hrep e
    exact add_mem (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) b)
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hgen : pb.gen = α := PowerBasis.ofAdjoinEqTop_gen hint hadj
  have hroot : ∀ y : K, y * y = algebraMap F K d → aeval y (minpoly F pb.gen) = 0 := by
    intro y hy
    rw [hgen, hmin]
    simp [sq, hy]
  let φ₁ : E →ₐ[F] K := pb.lift c (hroot c hc)
  let φ₂ : E →ₐ[F] K := pb.lift (-c) (hroot (-c) (by rw [neg_mul_neg]; exact hc))
  have hφ₁ : φ₁ α = c := by rw [← hgen]; exact pb.lift_gen _ _
  have hφ₂ : φ₂ α = -c := by rw [← hgen]; exact pb.lift_gen _ _
  refine ⟨ev φ₁, ev φ₂, ?_, ?_, fun c' => ⟨ev_alg φ₁ c', ev_alg φ₂ c'⟩, ?_, ?_⟩
  · intro s
    obtain ⟨a, b, rfl⟩ := hrepS s
    rw [sigR_rep σ hσα, ev_rep, ev_rep, hφ₁, hφ₂]
    ring
  · intro s
    obtain ⟨a, b, rfl⟩ := hrepS s
    rw [sigR_rep σ hσα, ev_rep, ev_rep, hφ₁, hφ₂]
    ring
  · intro s t h1 h2
    obtain ⟨a, b, rfl⟩ := hrepS s
    obtain ⟨a', b', rfl⟩ := hrepS t
    rw [ev_rep, ev_rep, hφ₁] at h1
    rw [ev_rep, ev_rep, hφ₂] at h2
    have ha : a = a' := by
      have h3 : (2 : K) * (a - a') = 0 := by linear_combination h1 + h2
      have h4 := (mul_eq_zero.1 h3).resolve_left h2K
      linear_combination h4
    have hb : b = b' := by
      have h3 : ((2 : K) * c) * (b - b') = 0 := by linear_combination h1 - h2
      have h4 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero h2K hc0)
      linear_combination h4
    rw [ha, hb]
  · intro p q
    refine ⟨algebraMap K (K ⊗[F] E) ((p + q) / 2) +
      algebraMap K (K ⊗[F] E) ((p - q) / (2 * c)) * ((1 : K) ⊗ₜ[F] α), ?_, ?_⟩
    · rw [ev_rep, hφ₁]
      field_simp
      ring
    · rw [ev_rep, hφ₂]
      field_simp
      ring
end Formalism.L2.SG.Pf.NcX.LT.LtSplSPf
