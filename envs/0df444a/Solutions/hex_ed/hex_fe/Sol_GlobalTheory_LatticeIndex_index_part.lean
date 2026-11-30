-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.index_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:45.146494+00:00
-- url     : https://prove2.me/submissions/007de6fa-1fb4-47f7-8070-7f8ddf68877e

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_fd.hex_bf.Thm_GlobalTheory_LatticeIndex_not_dvd_relIndex
import Theorems.hex_7e.hex_a2.Thm_GlobalTheory_LatticeIndex_index_range_matrix
import Theorems.hex_af.hex_29.Thm_GlobalTheory_LatticeIndex_incl_inj
import Theorems.hex_65.hex_93.Thm_GlobalTheory_LatticeIndex_mem_std
import Theorems.hex_99.hex_25.Thm_GlobalTheory_LatticeIndex_incl_mulVec
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
namespace GlobalTheory.LatticeIndex
theorem _root_.solution (Λ : GenLat E n) (N M ℓ : ℕ) (hL : Λ.LevOK N M) (hl : ℓ.Prime) (A : Adapt Λ N ℓ) (r : ℕ) :
    ((Algebra.norm ℤ A.q.det).natAbs ^ r).factorization ℓ = (Λ.mIdx N r).factorization ℓ ∧ Λ.mIdx N r ≠ 0 := by
  classical
  obtain ⟨hNodd, -, hNL⟩ := hL
  have hN : N ≠ 0 := hNodd.pos.ne'
  have hk₁ : A.k₁ ≠ 0 := by
    intro h0
    have := A.cop₁
    rw [h0, Nat.coprime_zero_left] at this
    exact hl.ne_one this
  let ι : (Fin n → 𝓞 E) →+ (Fin n → E) := (incl E n).toAddMonoidHom
  have hgq : A.g.det * A.q.det = ((A.k₁ * N : ℕ) : 𝓞 E) ^ n := by
    have := congrArg Matrix.det A.gq
    rwa [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
  have hc0 : ((A.k₁ * N : ℕ) : 𝓞 E) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast mul_ne_zero hk₁ hN)
  have hq0 : A.q.det ≠ 0 := fun h => hc0 (by rw [← hgq, h, mul_zero])
  have hg0 : A.g.det ≠ 0 := fun h => hc0 (by rw [← hgq, h, zero_mul])
  have hginj : Function.Injective A.g.mulVecLin := fun x y hxy => by
    have h0 : A.g.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hg0 h0)
  set large₂ := Λ.Ln.toAddSubgroup with hLg
  set X := (Ideal.span {(N : 𝓞 E)} • stdLat E n).toAddSubgroup with hX
  let L' := large₂.comap ι
  let X' := X.comap ι
  let Z' := (LinearMap.range A.g.mulVecLin).toAddSubgroup
  let Y' := (LinearMap.range (A.g * A.q).mulVecLin).toAddSubgroup
  have hmemX : ∀ v, v ∈ X ↔ ∃ s ∈ stdLat E n, (N : 𝓞 E) • s = v := fun v => by
    simp only [hX, Submodule.mem_toAddSubgroup, Submodule.ideal_span_singleton_smul]
    exact Submodule.mem_smul_pointwise_iff_exists _ _ _
  have hX' : ∀ b, b ∈ X' ↔ ∃ u, (N : 𝓞 E) • u = b := by
    intro b
    show incl E n b ∈ X ↔ _
    rw [hmemX]
    constructor
    · rintro ⟨s, hs, hsb⟩
      obtain ⟨u, rfl⟩ := (mem_std (E := E)).mp hs
      exact ⟨u, incl_inj (by rw [map_smul, hsb])⟩
    · rintro ⟨u, rfl⟩
      exact ⟨incl E n u, (mem_std (E := E)).mpr ⟨u, rfl⟩, (map_smul _ _ _).symm⟩
  have hXL : X'.relIndex L' = X.relIndex large₂ := by
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self]
    intro v hv
    have hv' : v ∈ Λ.La ⊓ stdLat E n := hv
    obtain ⟨u, rfl⟩ := (mem_std (E := E)).mp (Submodule.mem_inf.mp hv').2
    exact ⟨u, rfl⟩
  have hXL' : X' ≤ L' := fun b hb => hNL hb
  have hYX : Y' ≤ X' := by
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    refine (hX' _).mpr ⟨(A.k₁ : 𝓞 E) • u, ?_⟩
    rw [Matrix.mulVecLin_apply, A.gq, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, Nat.cast_mul, mul_comm]
  have hYZ : Y' ≤ Z' := by
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨A.q.mulVec u, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  have hZL : Z' ≤ L' := by
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    show incl E n (A.g.mulVec u) ∈ Λ.Ln
    rw [incl_mulVec]
    exact A.cols _ ((mem_std (E := E)).mpr ⟨u, rfl⟩)
  have hYL : Y' ≤ L' := hYX.trans hXL'
  have hYZval : Y'.relIndex Z' = (Algebra.norm ℤ A.q.det).natAbs := by
    have e1 : Y' = (LinearMap.range A.q.mulVecLin).toAddSubgroup.map
        (A.g.mulVecLin : (Fin n → 𝓞 E) →+ (Fin n → 𝓞 E)) := by
      show (LinearMap.range (A.g * A.q).mulVecLin).toAddSubgroup = _
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      rfl
    have e2 : Z' = (⊤ : Submodule (𝓞 E) (Fin n → 𝓞 E)).toAddSubgroup.map
        (A.g.mulVecLin : (Fin n → 𝓞 E) →+ (Fin n → 𝓞 E)) := by
      show (LinearMap.range A.g.mulVecLin).toAddSubgroup = _
      rw [LinearMap.range_eq_map]
      rfl
    rw [e1, e2, AddSubgroup.relIndex_map_map_of_injective _ _ hginj, Submodule.top_toAddSubgroup,
      AddSubgroup.relIndex_top_right]
    exact index_range_matrix A.q hq0
  have hYtop : Y'.index ≠ 0 := by
    rw [index_range_matrix (A.g * A.q) (by rw [Matrix.det_mul]; exact mul_ne_zero hg0 hq0)]
    exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (by rw [Matrix.det_mul]; exact mul_ne_zero hg0 hq0))
  have e1 := AddSubgroup.relIndex_mul_relIndex Y' X' L' hYX hXL'
  have e2 := AddSubgroup.relIndex_mul_relIndex Y' Z' L' hYZ hZL
  have e3 := AddSubgroup.relIndex_mul_relIndex Y' L' ⊤ hYL le_top
  rw [AddSubgroup.relIndex_top_right, AddSubgroup.relIndex_top_right] at e3
  have h0 : Y'.relIndex L' ≠ 0 := fun h => hYtop (by rw [← e3, h, zero_mul])
  have h1 : Y'.relIndex X' * X'.relIndex L' ≠ 0 := by rw [e1]; exact h0
  have h2 : Y'.relIndex Z' * Z'.relIndex L' ≠ 0 := by rw [e2]; exact h0
  obtain ⟨hYX0, hXL0⟩ := mul_ne_zero_iff.mp h1
  obtain ⟨hYZ0, hZL0⟩ := mul_ne_zero_iff.mp h2
  have d1 : ¬ ℓ ∣ Y'.relIndex X' := by
    refine not_dvd_relIndex Y' X' A.k₁ ℓ hl A.cop₁ hYX0 fun b hb => ?_
    obtain ⟨u, rfl⟩ := (hX' b).mp hb
    refine LinearMap.mem_range.mpr ⟨u, ?_⟩
    rw [Matrix.mulVecLin_apply, A.gq, Matrix.smul_mulVec, Matrix.one_mulVec, ← Nat.cast_smul_eq_nsmul (𝓞 E),
      smul_smul, Nat.cast_mul]
  have d2 : ¬ ℓ ∣ Z'.relIndex L' := by
    refine not_dvd_relIndex Z' L' A.k₁ ℓ hl A.cop₁ hZL0 fun b hb => ?_
    obtain ⟨v, hv, hkv⟩ := A.spans _ hb
    obtain ⟨u, rfl⟩ := (mem_std (E := E)).mp hv
    refine LinearMap.mem_range.mpr ⟨u, incl_inj ?_⟩
    rw [Matrix.mulVecLin_apply, incl_mulVec, ← hkv, map_nsmul, Nat.cast_smul_eq_nsmul]
    rfl
  have key : (X'.relIndex L').factorization ℓ = (Y'.relIndex Z').factorization ℓ := by
    have a1 := congrArg (fun t => t.factorization ℓ) e1
    have a2 := congrArg (fun t => t.factorization ℓ) e2
    simp only [Nat.factorization_mul hYX0 hXL0, Nat.factorization_mul hYZ0 hZL0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd d1, Nat.factorization_eq_zero_of_not_dvd d2, zero_add, add_zero] at a1 a2
    rw [a1, ← a2]
  rw [hYZval] at key
  refine ⟨?_, ?_⟩
  · show _ = ((X.relIndex large₂) ^ r).factorization ℓ
    rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply, ← hXL, key]
  · show (X.relIndex large₂) ^ r ≠ 0
    rw [← hXL]
    exact pow_ne_zero _ hXL0
end GlobalTheory.LatticeIndex
