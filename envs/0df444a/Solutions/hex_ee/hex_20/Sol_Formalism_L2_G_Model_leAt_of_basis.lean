-- Prove2me | solution 1 for Formalism.L2.G.Model.leAt_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:54.287083+00:00
-- url     : https://prove2.me/submissions/b3b2f78c-3a9b-4371-98a6-0f20d7381cb1

import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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


section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
private theorem exists_twistVec_smul_eq_smul_twistVec {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
    (h : HidaSetting p n' W Qq O Kf ι σ j w) {k : ℕ} (s : ℕ) (a : W) (x : Fin k → Qq) :
    ∃ b : O, twistVec ι σ s (a • x) = b • twistVec ι σ s x := by
  have hσ : ∀ (t : ℕ) (x : W), ∃ y : W, (σ ^ t) (algebraMap W Qq x) = algebraMap W Qq y := by
    intro t
    induction t with
    | zero => exact fun x => ⟨x, by simp⟩
    | succ t ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := h.frob y
      refine ⟨y ^ p + (p : W) * z, ?_⟩
      have hs : (σ ^ (t + 1)) (algebraMap W Qq x) = σ ((σ ^ t) (algebraMap W Qq x)) := by
        rw [pow_succ']
        rfl
      rw [hs, hy, hz]
  obtain ⟨y, hy⟩ := hσ s a
  refine ⟨j y, ?_⟩
  funext i
  simp only [twistVec, Pi.smul_apply, Algebra.smul_def, map_mul, hy, h.ι_comp]
private theorem leAt_eq_colSpan_la_tw_mul_lb_D_of_edgeBasis {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
    (h : HidaSetting p n' W Qq O Kf ι σ j w) (m r : ℕ) (e : Edge W Qq (m + 1))
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hgb : IsEdgeBasis p r e g) (s : ℕ) :
    LeAt p ι σ w s e = colSpan O (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w)) := by
  obtain ⟨_, hsrc, htgt⟩ := hgb
  haveI := h.frac_alt
  have hpW : (p : W) ≠ 0 := h.p_unif.ne_zero
  have hpQ : (p : Qq) ≠ 0 := by
    have := (IsFractionRing.injective W Qq).ne hpW
    simpa using this
  have hpK : (p : Kf) ≠ 0 := by
    have := (map_ne_zero ι).mpr hpQ
    simpa using this
  have hpw : (p : Kf) = (algebraMap O Kf w) ^ 2 := by rw [← map_pow, h.w_sq, map_natCast]
  have hw0 : algebraMap O Kf w ≠ 0 := by
    intro h0
    apply hpK
    rw [hpw, h0]
    ring
  have tadd : ∀ x y : Fin (m + 1) → Qq, twistVec ι σ s (x + y) = twistVec ι σ s x + twistVec ι σ s y := by
    intro x y
    funext i
    simp [twistVec]
  have tzero : twistVec ι σ s (0 : Fin (m + 1) → Qq) = 0 := by
    funext i
    simp [twistVec]
  have tcol : ∀ c : Fin (m + 1), twistVec ι σ s (fun i => g i c) = fun i => la_tw ι σ s g i c := by
    intro c
    funext i
    simp [twistVec, la_tw, RingHom.mapMatrix_apply]
  have Rcol : ∀ c : Fin (m + 1), (fun i => (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w)) i c) =
      (if c.val < r then (algebraMap O Kf w)⁻¹ else 1) • fun i => la_tw ι σ s g i c := by
    intro c
    funext i
    unfold lb_D
    rw [Matrix.mul_diagonal]
    split_ifs <;> simp [mul_comm]
  unfold LeAt
  rw [htgt]
  set T : (Fin (m + 1) → Qq) → (Fin (m + 1) → Kf) :=
    fun v => (algebraMap O Kf w)⁻¹ • twistVec ι σ s ((p : W) • v) with hT
  have Tadd : ∀ x y, T (x + y) = T x + T y := by
    intro x y
    simp only [hT, smul_add, tadd]
  have Tzero : T 0 = 0 := by
    simp only [hT, smul_zero, tzero]
  have Tsmul : ∀ (a : W) (x : Fin (m + 1) → Qq), ∃ b : O, T (a • x) = b • T x := by
    intro a x
    obtain ⟨b, hb⟩ := exists_twistVec_smul_eq_smul_twistVec h s a ((p : W) • x)
    refine ⟨b, ?_⟩
    simp only [hT]
    rw [smul_comm (p : W) a x, hb]
    exact smul_comm _ _ _
  have key : ∀ c : Fin (m + 1),
      T (fun i => (g * Matrix.diagonal fun c : Fin (m + 1) => if c.val < r then ((p : Qq))⁻¹ else 1) i c) =
        (if c.val < r then (algebraMap O Kf w)⁻¹ else algebraMap O Kf w) • fun i => la_tw ι σ s g i c := by
    clear Tadd Tzero Tsmul Rcol tcol tadd tzero hsrc htgt hpW hpQ
    intro c
    funext i
    have e1 : (g * Matrix.diagonal fun c : Fin (m + 1) => if c.val < r then ((p : Qq))⁻¹ else 1) i c =
        g i c * (if c.val < r then ((p : Qq))⁻¹ else 1) := Matrix.mul_diagonal _ _ _ _
    simp only [hT, Pi.smul_apply, smul_eq_mul, twistVec, e1]
    simp only [Algebra.smul_def, map_natCast, map_mul]
    split_ifs with hc
    · simp [la_tw, RingHom.mapMatrix_apply, map_inv₀]
      field_simp
      try simp
    · simp [la_tw, RingHom.mapMatrix_apply]
      rw [hpw]
      field_simp
  have hext : extO O ι σ s e.src = colSpan O (la_tw ι σ s g) := by
    rw [hsrc]
    unfold extO colSpan
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, rfl⟩ := hx
        exact Submodule.subset_span ⟨c, (tcol c).symm⟩
      | zero => rw [tzero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [tadd]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        obtain ⟨b, hb⟩ := exists_twistVec_smul_eq_smul_twistVec h s a x
        rw [hb]
        exact Submodule.smul_mem _ _ hx
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact Submodule.subset_span ⟨fun i => g i c, Submodule.subset_span ⟨c, rfl⟩, tcol c⟩
  rw [hext]
  unfold colSpan
  apply le_antisymm
  · apply sup_le
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      by_cases hc : c.val < r
      · have hA : (fun i => la_tw ι σ s g i c) =
            w • (fun i => (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w)) i c) := by
          rw [Rcol c, if_pos hc, ← algebraMap_smul Kf w, smul_smul, mul_inv_cancel₀ hw0, one_smul]
        rw [SetLike.mem_coe]
        beta_reduce
        rw [hA]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
      · have hA : (fun i => la_tw ι σ s g i c) =
            (fun i => (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w)) i c) := by
          rw [Rcol c, if_neg hc, one_smul]
        rw [SetLike.mem_coe]
        beta_reduce
        rw [hA]
        exact Submodule.subset_span ⟨c, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe] at hv ⊢
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, rfl⟩ := hx
        beta_reduce
        rw [key c]
        by_cases hc : c.val < r
        · rw [if_pos hc]
          exact Submodule.subset_span ⟨c, by beta_reduce; rw [Rcol c, if_pos hc]⟩
        · rw [if_neg hc, algebraMap_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, ?_⟩)
          beta_reduce
          rw [Rcol c, if_neg hc, one_smul]
      | zero => rw [Tzero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [Tadd]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        obtain ⟨b, hb⟩ := Tsmul a x
        rw [hb]
        exact Submodule.smul_mem _ _ hx
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    by_cases hc : c.val < r
    · have hk := key c
      rw [if_pos hc] at hk
      rw [Rcol c, if_pos hc, ← hk]
      apply Submodule.mem_sup_right
      exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨c, rfl⟩, rfl⟩
    · rw [Rcol c, if_neg hc, one_smul]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨c, rfl⟩)
section
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
end
section
variable {Qq Kf : Type} [Field Qq] [Field Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ}
end
end Formalism.L2.G.Model
end
end

set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.L2.G.Model
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (m r : ℕ) (e : Edge W Qq (m + 1))
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hgb : IsEdgeBasis p r e g) (s : ℕ) :
    LeAt p ι σ w s e = colSpan O (la_tw ι σ s g * lb_D (m + 1) r (algebraMap O Kf w)) := by
  exact leAt_eq_colSpan_la_tw_mul_lb_D_of_edgeBasis h m r e g hgb s
end Formalism.L2.G.Model
