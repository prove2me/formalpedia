-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.count_bijection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:04:22.027158+00:00
-- url     : https://prove2.me/submissions/e5c0f496-2c74-4a77-8142-f8f49c030b48

import Mathlib
import Definitions.hex_2a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramIff
import Definitions.hex_8c.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_12.Thm_PI_UnitaryGroupMassFormula_CntFormula_gram_iff
import Theorems.hex_89.hex_96.Thm_PI_UnitaryGroupMassFormula_CntFormula_liftF_mem
import Theorems.hex_1b.hex_77.Thm_PI_UnitaryGroupMassFormula_CntFormula_mk_eq_iff
import Theorems.hex_11.hex_7a.Thm_PI_UnitaryGroupMassFormula_CntFormula_prim_iff
import Theorems.hex_47.hex_46.Thm_PI_UnitaryGroupMassFormula_CntFormula_resF_bil
import Theorems.hex_eb.hex_78.Thm_PI_UnitaryGroupMassFormula_CntFormula_resF_coe
import Theorems.hex_67.hex_9f.Thm_PI_UnitaryGroupMassFormula_CntFormula_resF_liftF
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S
open Classical ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : CountBij := by
  intro F E _ _ _ _ _ _ _ M hl _ e hes hO V _ _ H Λ π Ph hπ ϖ hϖ ι _ _ G₀ h1 h2 h3
  haveI := hl
  have hπa := hπ.1
  have hπL := hπ.2.1
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let lift : (Fin (Module.finrank E V) → 𝓀[F]) → (Fin (Module.finrank E V) → 𝓀[F]) → V := fun X1 Y1 =>
    π.symm ((fun k => liftF F (X1 k)), fun k => liftF F (Y1 k))
  have hlift : ∀ X1 Y1, π (lift X1 Y1) = ((fun k => liftF F (X1 k)), fun k => liftF F (Y1 k)) :=
    fun _ _ => AddEquiv.apply_symm_apply _ _
  have hliftL : ∀ X1 Y1, lift X1 Y1 ∈ Λ := fun X1 Y1 =>
    (hπL _).2 (by rw [hlift]; exact ⟨fun k => liftF_mem F _, fun k => liftF_mem F _⟩)
  have hred1 : ∀ X1 Y1 k, resF F ((π (lift X1 Y1)).1 k) = X1 k := by
    intro X1 Y1 k; rw [hlift]; exact resF_liftF F _
  have hred2 : ∀ X1 Y1 k, resF F ((π (lift X1 Y1)).2 k) = Y1 k := by
    intro X1 Y1 k; rw [hlift]; exact resF_liftF F _
  let Gm : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝓀[F] := Matrix.of fun i j => resF F ((e (G₀ (σ.symm j) (σ.symm i))).1)
  let Ph' := Ph.map (IsLocalRing.residue 𝒪[F])
  let g : (Fin (Fintype.card ι) → Fin (Module.finrank E V) → 𝓀[F]) × (Fin (Fintype.card ι) → Fin (Module.finrank E V) → 𝓀[F]) →
      (ι → V ⧸ H.smulLat (algebraMap F E (ϖ : F)) Λ) := fun XY a =>
    Submodule.Quotient.mk (p := H.smulLat (algebraMap F E (ϖ : F)) Λ) (lift (XY.1 (σ a)) (XY.2 (σ a)))
  let S : Set ((Fin (Fintype.card ι) → Fin (Module.finrank E V) → 𝓀[F]) × (Fin (Fintype.card ι) → Fin (Module.finrank E V) → 𝓀[F])) :=
    {XY | LinearIndependent 𝓀[F] XY.1 ∧ LinearIndependent 𝓀[F] XY.2 ∧
      ∀ i j, ∑ k, ∑ l, XY.1 i k * Ph' k l * XY.2 j l = Gm i j}
  have hL := fun (v : ι → V) (hv : ∀ a, v a ∈ Λ) a => (hπL (v a)).1 (hv a)
  have hR : Set.range (fun v : {v : ι → V // H.Prim Λ v ∧ ∀ a b,
      H.h (v b) (v a) - G₀ a b ∈ Submodule.span M.L.O {algebraMap F E (ϖ : F)}} =>
      fun a => Submodule.Quotient.mk (p := H.smulLat (algebraMap F E (ϖ : F)) Λ) (v.1 a)) = g '' S := by
    ext c
    constructor
    · rintro ⟨⟨v, hP, hG⟩, rfl⟩
      have hv : ∀ a, v a ∈ Λ := hP.1
      have hpr := (prim_iff e hO H Λ π hπa hπL hϖ v hv).1 hP
      have hgr := (gram_iff e hes hO H Λ π Ph hπ hϖ G₀ h1 h2 v hv).1 hG
      refine ⟨((fun i k => resF F ((π (v (σ.symm i))).1 k)), fun i k => resF F ((π (v (σ.symm i))).2 k)),
        ⟨hpr.1.comp σ.symm σ.symm.injective, hpr.2.comp σ.symm σ.symm.injective, ?_⟩, ?_⟩
      · intro i j
        have := hgr (σ.symm j) (σ.symm i)
        rw [resF_bil _ _ (hL v hv _).1 (hL v hv _).2 Ph] at this
        exact this
      · funext a
        show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [mk_eq_iff e H Λ π hπa hπL hϖ (hliftL _ _) (hv a)]
        refine ⟨fun k => ?_, fun k => ?_⟩
        · rw [hred1]; simp
        · rw [hred2]; simp
    · rintro ⟨XY, ⟨hX, hY, hE⟩, rfl⟩
      let v : ι → V := fun a => lift (XY.1 (σ a)) (XY.2 (σ a))
      have hv : ∀ a, v a ∈ Λ := fun a => hliftL _ _
      have hr1 : (redM F fun a => (π (v a)).1) = XY.1 ∘ σ := by
        funext a k; exact hred1 _ _ k
      have hr2 : (redM F fun a => (π (v a)).2) = XY.2 ∘ σ := by
        funext a k; exact hred2 _ _ k
      have hP : H.Prim Λ v := (prim_iff e hO H Λ π hπa hπL hϖ v hv).2
        ⟨by rw [hr1]; exact hX.comp σ σ.injective, by rw [hr2]; exact hY.comp σ σ.injective⟩
      have hG := (gram_iff e hes hO H Λ π Ph hπ hϖ G₀ h1 h2 v hv).2 (by
        intro a b
        rw [resF_bil _ _ (hL v hv _).1 (hL v hv _).2 Ph]
        have := hE (σ b) (σ a)
        simp only [Gm, Matrix.of_apply, Equiv.symm_apply_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hred1, hred2]
        rfl)
      exact ⟨⟨v, hP, hG⟩, rfl⟩
  have hinj : Set.InjOn g S := by
    intro XY _ XY' _ heq
    have hc : ∀ a, (∀ k, XY.1 (σ a) k = XY'.1 (σ a) k) ∧ ∀ k, XY.2 (σ a) k = XY'.2 (σ a) k := by
      intro a
      have := (mk_eq_iff e H Λ π hπa hπL hϖ (hliftL _ _) (hliftL _ _)).1 (congrFun heq a)
      simp only [hred1, hred2] at this
      exact this
    refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
    · have := (hc (σ.symm i)).1 k
      simpa using this
    · have := (hc (σ.symm i)).2 k
      simpa using this

  have hrank : Gm.rank = Fintype.card ι := by
    let A : Matrix ι ι 𝒪[F] := Matrix.of fun a b => ⟨(e (G₀ a b)).1, ((hO _).1 (h1 a b)).1⟩
    let φ : E →+* F := (RingHom.fst F F).comp (e : E →+* F × F)
    have hA : ((A.det : 𝒪[F]) : F) = φ G₀.det := by
      rw [← 𝒪[F].coe_subtype, RingHom.map_det, RingHom.map_det]
      congr 1
    obtain ⟨y, hy, hdy⟩ := h3
    have hyO := ((hO y).1 hy).1
    have hAu : IsUnit A.det := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hyO⟩, Subtype.ext ?_⟩
      rw [Subring.coe_mul, hA]
      have := congrArg φ hdy
      rw [map_mul, map_one] at this
      simpa [φ] using this
    have hGm : Gm = Matrix.reindex σ σ (A.map (IsLocalRing.residue 𝒪[F])).transpose := by
      ext i j
      simp only [Gm, A, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        Matrix.map_apply]
      rw [← resF_coe]
    rw [Matrix.rank_of_isUnit Gm ?_, Fintype.card_fin]
    rw [Matrix.isUnit_iff_isUnit_det, hGm, Matrix.det_reindex_self, Matrix.det_transpose]
    have : (A.map (IsLocalRing.residue 𝒪[F])) = (IsLocalRing.residue 𝒪[F]).mapMatrix A := rfl
    rw [this, ← RingHom.map_det]
    exact hAu.map _
  refine ⟨Gm, hrank, ?_⟩
  have hq : (Nat.card 𝓀[F] : ℝ) ≠ 0 := by
    have : 0 < Nat.card 𝓀[F] := Nat.card_pos
    exact_mod_cast this.ne'
  unfold Loc.HermSp.dens
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ hq), hR, Nat.card_coe_set_eq, hinj.ncard_image]
  rfl
end PI.UnitaryGroupMassFormula.CntFormula
