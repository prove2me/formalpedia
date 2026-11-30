-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.dual_le_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:10:53.944583+00:00
-- url     : https://prove2.me/submissions/bb9e408d-f8ef-4631-979d-20c7f938f6ed

import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Theorems.hex_04.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_star_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b3.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_card_quot_nat
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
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
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S S' : HSpace E) (ι : S'.V →ₗ[E] S.V) (hι : HSpace.IsIsomEmb S' S ι) (z0 : S.V)
    (horth : ∀ x, S.hT (ι x) z0 = 0) (T : ℕ) (hT0 : T ≠ 0) (hz0 : S.hT z0 z0 = (T : E))
    (γ : S.V ≃ₗ[E] S.V) (hγ : ∀ x y, S.hT (γ x) (γ y) = S.hT x y)
    (L : Submodule (𝓞 E) S.V) (hint : L ≤ Formalism.HermitianLatticesTheory.dual S.hT L)
    (hidx : L.toAddSubgroup.relIndex (Formalism.HermitianLatticesTheory.dual S.hT L).toAddSubgroup = T ^ Module.finrank ℚ E)
    (L' : Submodule (𝓞 E) S'.V)
    (htil : Formalism.HermitianLatticesTheory.gmap γ L = L'.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0}) :
    Formalism.HermitianLatticesTheory.dual S'.hT L' ≤ L' := by
  have hTE : (T : E) ≠ 0 := Nat.cast_ne_zero.2 hT0
  have horth' : ∀ x, S.hT z0 (ι x) = 0 := by
    intro x
    have := S.herm.eq (ι x) z0
    rw [horth, map_zero] at this
    exact this.symm

  have huniq : ∀ (v : S'.V) (t : E), ι v + t • z0 = 0 → v = 0 ∧ t = 0 := by
    intro v t h
    have h1 : S.hT z0 (ι v + t • z0) = 0 := by rw [h, map_zero]
    rw [map_add, map_smul, horth', hz0, smul_eq_mul, zero_add, mul_eq_zero] at h1
    have ht : t = 0 := h1.resolve_right hTE
    refine ⟨?_, ht⟩
    rw [ht, zero_smul, add_zero] at h
    apply S'.nondeg.2 v
    intro x
    rw [← hι, h, map_zero]

  have hdec : ∀ l ∈ L, ∃ l' ∈ L', ∃ a : 𝓞 E, γ l = ι l' + (a : E) • z0 := by
    intro l hl
    have : γ l ∈ Formalism.HermitianLatticesTheory.gmap γ L := ⟨l, hl, rfl⟩
    rw [htil, Submodule.mem_sup] at this
    obtain ⟨y, ⟨l', hl', rfl⟩, w, hw, hsum⟩ := this
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨l', hl', a, by rw [← hsum, algebraMap_smul]; rfl⟩
  have hcomp : ∀ (l' : S'.V), l' ∈ L' → ∀ a : 𝓞 E, γ.symm (ι l' + (a : E) • z0) ∈ L := by
    intro l' hl' a
    have : ι l' + (a : E) • z0 ∈ Formalism.HermitianLatticesTheory.gmap γ L := by
      rw [htil]
      refine Submodule.add_mem_sup ⟨l', hl', rfl⟩ ?_
      exact Submodule.mem_span_singleton.2 ⟨a, (algebraMap_smul E a z0).symm⟩
    obtain ⟨l, hl, he⟩ := this
    have : l = γ.symm (ι l' + (a : E) • z0) := by rw [← he]; simp
    rw [← this]; exact hl
  have hpair : ∀ (v : S'.V) (a t : E), S.hT (ι v + a • z0) (t • z0) = star a * t * (T : E) := by
    intro v a t
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ₂, map_smul, horth, hz0, smul_eq_mul,
      starRingEnd_apply, zero_add]
    ring
  have hpair2 : ∀ (v x : S'.V) (a : E), S.hT (ι v + a • z0) (ι x) = S'.hT v x := by
    intro v x a
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ₂, horth', smul_zero, add_zero]
    exact hι v x
  set q : S.V := γ.symm ((T : E)⁻¹ • z0) with hq
  have hγq : γ q = (T : E)⁻¹ • z0 := by simp [hq]

  have hqd : q ∈ Formalism.HermitianLatticesTheory.dual S.hT L := by
    rw [Formalism.L2.Herm.mem_dual]
    intro l hl
    obtain ⟨l', _, a, ha⟩ := hdec l hl
    rw [← hγ, ha, hγq, hpair, mul_assoc, inv_mul_cancel₀ hTE, mul_one]
    exact star_int a
  set Q : Submodule (𝓞 E) S.V := L ⊔ Submodule.span (𝓞 E) {q} with hQ
  have hLQ : L ≤ Q := le_sup_left
  have hQd : Q ≤ Formalism.HermitianLatticesTheory.dual S.hT L :=
    sup_le hint ((Submodule.span_singleton_le_iff_mem _ _).2 hqd)

  let φ : 𝓞 E →+ S.V := (LinearMap.toSpanSingleton (𝓞 E) S.V q).toAddMonoidHom
  have hrange : (Submodule.span (𝓞 E) {q}).toAddSubgroup = φ.range := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton, AddMonoidHom.mem_range, φ,
      LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
  have hcomap : L.toAddSubgroup.comap φ = (Ideal.span {((T : ℕ) : 𝓞 E)}).toAddSubgroup := by
    ext a
    simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, φ, LinearMap.toAddMonoidHom_coe,
      LinearMap.toSpanSingleton_apply, Ideal.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨l', _, b, hb⟩ := hdec _ h
      rw [← algebraMap_smul E a q, map_smul, hγq, smul_smul] at hb
      have h2 := huniq (-l') ((a : E) * (T : E)⁻¹ - (b : E)) (by
        rw [map_neg, sub_smul, hb]; abel)
      have h3 : (a : E) = (T : E) * (b : E) := by
        have := h2.2
        field_simp at this
        linear_combination this
      refine ⟨b, ?_⟩
      apply RingOfIntegers.coe_injective
      push_cast
      exact h3
    · rintro ⟨b, rfl⟩
      convert hcomp 0 (zero_mem _) b using 1
      have e1 : algebraMap (𝓞 E) E (((T : ℕ) : 𝓞 E) * b) = (T : E) * (b : E) := by simp
      rw [map_zero, zero_add, hq, ← algebraMap_smul E (((T : ℕ) : 𝓞 E) * b), e1, ← LinearEquiv.map_smul, smul_smul]
      congr 2
      field_simp
  have hLQi : L.toAddSubgroup.relIndex Q.toAddSubgroup = T ^ Module.finrank ℚ E := by
    rw [hQ, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left, hrange, ← AddSubgroup.index_comap,
      hcomap, ← card_quot_nat E T]
    rfl
  have hQi : Q.toAddSubgroup.relIndex (Formalism.HermitianLatticesTheory.dual S.hT L).toAddSubgroup = 1 := by
    have h := AddSubgroup.relIndex_mul_relIndex _ _ _ (Submodule.toAddSubgroup_mono hLQ)
      (Submodule.toAddSubgroup_mono hQd)
    rw [hLQi, hidx] at h
    have hp : 0 < T ^ Module.finrank ℚ E := pow_pos (Nat.pos_of_ne_zero hT0) _
    exact (Nat.mul_eq_left hp.ne').1 h
  have hdQ : Formalism.HermitianLatticesTheory.dual S.hT L ≤ Q :=
    (Submodule.toAddSubgroup_le _ _).1 (AddSubgroup.relIndex_eq_one.1 hQi)

  intro x hx
  have hw : γ.symm (ι x) ∈ Formalism.HermitianLatticesTheory.dual S.hT L := by
    rw [Formalism.L2.Herm.mem_dual]
    intro l hl
    obtain ⟨l', hl', a, ha⟩ := hdec l hl
    rw [← hγ, ha, LinearEquiv.apply_symm_apply, hpair2]
    exact (Formalism.L2.Herm.mem_dual S' L' x).1 hx l' hl'
  obtain ⟨l, hl, r, hr, hsum⟩ := Submodule.mem_sup.1 (hdQ hw)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hr
  obtain ⟨l', hl', a, ha⟩ := hdec l hl
  have he : ι x = ι l' + (a : E) • z0 + (b : E) • ((T : E)⁻¹ • z0) := by
    have := congrArg γ hsum
    rw [LinearEquiv.apply_symm_apply, map_add, ha, ← algebraMap_smul E b q, map_smul, hγq] at this
    exact this.symm
  have h2 := huniq (x - l') (-((a : E) + (b : E) * (T : E)⁻¹)) (by
    rw [map_sub, he, neg_smul, add_smul, smul_smul]; abel)
  have : x = l' := sub_eq_zero.1 h2.1
  rw [this]; exact hl'
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
