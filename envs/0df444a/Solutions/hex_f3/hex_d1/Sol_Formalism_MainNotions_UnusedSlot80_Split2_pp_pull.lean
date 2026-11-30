-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split2.pp_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:24.34818+00:00
-- url     : https://prove2.me/submissions/ab8f0564-ccd3-4204-bc34-feac33274197

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Theorems.hex_cf.hex_60.Thm_Formalism_MainNotions_UnusedSlot80_Split2_e_tf
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_64.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_ind
import Theorems.hex_0d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mapA_smul
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
import Theorems.hex_1f.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_map__pow_c5b715685b4b
import Theorems.hex_4e.hex_73.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_smul_mem_N__dcd61c9ecbaa
import Theorems.hex_22.hex_48.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split___letE_e_6b33b42186ff
import Theorems.hex_58.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulA_4b20ba302b36
import Theorems.hex_d9.hex_ce.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split2
theorem _root_.solution [NeZero n] [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hone : IsCrys PD W.one.ρ) {T₂ Y : LocLat G Qp LL O} {ι : LatHom T₂.L Y.L}
    {π : LatHom Y.L W.one.L} (hYc : IsCrys PD Y.ρ) (hmid : ∀ u, W.map π u = 0 → ∃ x, W.map ι x = u)
    (hinjι : ∀ x, W.map ι x = 0 → x = 0) (hπι : ∀ x, W.map π (W.map ι x) = 0)
    (h6d : ∀ x : W.DD T₂, W.map ι x ∈ W.N Y → x ∈ W.N T₂) {e : W.DD W.one}
    (heSpan : W.N W.one = Submodule.span (LetA O n) {e}) (heφ : W.φD W.one e = e)
    (heγ : ∀ g, W.γD W.one g e = e) (c : ZMod n) {g : LetA O n} (hg : g ∈ W.AΔ) {y : W.DD Y}
    (hy : Formalism.MainNotions.LiftingTheory.InNΔi W Y c y) (hyπ : W.map π y = g • ((letE c : LetA O n) • e)) (e' : ℕ)
    (x : W.DD T₂) (hx : W.map ι x ∈ Pp W Y c e') : (W.φA ^ e') g • x ∈ Pp W T₂ c e' := by
  have inj : ∀ x x' : W.DD T₂, W.map ι x = W.map ι x' → x = x' := fun x x' h =>
    sub_eq_zero.1 (hinjι _ (by rw [map_sub, h, sub_self]))
  have htf := e_tf W hinj hone heSpan
  have hφe : ((W.φD W.one) ^ e') ((letE c : LetA O n) • e) = (letE (c + (e' : ZMod n)) : LetA O n) • e :=
    Split.φ_letE_e W e heφ c e'
  have key : ∀ u ∈ Pp W Y c e', ∃ (θ : LetA O n), ∃ v ∈ Pp W T₂ c e',
      W.map π u = θ • ((letE (c + (e' : ZMod n)) : LetA O n) • e) ∧
      (W.φA ^ e') g • u - θ • ((W.φD Y) ^ e') y = W.map ι v := by
    refine Relay2.Pp_ind W Y c e' _ ⟨0, 0, (Pp W T₂ c e').zero_mem, by simp, by simp⟩ ?_ ?_ ?_
    · rintro u₁ u₂ ⟨θ₁, v₁, hv₁, h₁, e₁⟩ ⟨θ₂, v₂, hv₂, h₂, e₂⟩
      refine ⟨θ₁ + θ₂, v₁ + v₂, (Pp W T₂ c e').add_mem hv₁ hv₂, by rw [map_add, h₁, h₂, add_smul], ?_⟩
      rw [map_add, ← e₁, ← e₂, smul_add, add_smul]
      abel
    · rintro u ⟨θ, v, hv, h, e₁⟩
      refine ⟨-θ, -v, (Pp W T₂ c e').neg_mem hv, by rw [map_neg, h, neg_smul], ?_⟩
      rw [map_neg, ← e₁, smul_neg, neg_smul]
      abel
    · intro a ha z hz

      have hzN : W.map π z ∈ W.N W.one := W.map_N π hYc hone z hz.1.1
      rw [heSpan, Submodule.mem_span_singleton] at hzN
      obtain ⟨h₀, hh₀⟩ := hzN
      have hzc : (letE c : LetA O n) • z = z := Relay2.InNΔi_letter W Y c hz
      have hπz : W.map π z = h₀ • ((letE c : LetA O n) • e) := by
        rw [← hzc, Relay2.mapA_smul, ← hh₀, smul_comm]
      have hh₀Δ : h₀ ∈ W.AΔ := fun δ hδ => by
        have e1 : (W.γA δ h₀ - h₀) • e = 0 := by
          rw [sub_smul, ← heγ δ, ← γD_smulA, heγ δ, hh₀, ← W.map_γ, hz.1.2 δ hδ, sub_self]
        exact sub_eq_zero.1 (htf _ e1)

      have hnπ : W.map π (W.π₀ ^ 0 • (g • z - h₀ • y)) = 0 := by
        rw [pow_zero, one_smul, map_sub, Relay2.mapA_smul, Relay2.mapA_smul, hπz, hyπ, smul_comm g h₀,
          sub_self]
      have hnNΔ : g • z - h₀ • y ∈ W.NΔ Y :=
        (W.NΔ Y).sub_mem (PhiPowers.smul_mem_NΔ W Y hg hz.1) (PhiPowers.smul_mem_NΔ W Y hh₀Δ hy.1)
      have hnc : (letE c : LetA O n) • (g • z - h₀ • y) = g • z - h₀ • y := by
        rw [smul_sub, smul_comm _ g, smul_comm _ h₀, hzc, Relay2.InNΔi_letter W Y c hy]
      rw [pow_zero, one_smul] at hnπ
      obtain ⟨m, hm⟩ := hmid _ hnπ
      have hmN : m ∈ W.N T₂ := h6d m (by rw [hm]; exact hnNΔ.1)
      have hmi : Formalism.MainNotions.LiftingTheory.InNΔi W T₂ c m := Relay2.InNΔi_of W T₂ c
        ⟨hmN, fun δ hδ => inj _ _ (by rw [W.map_γ, hm, hnNΔ.2 δ hδ])⟩ (inj _ _ (by rw [Relay2.mapA_smul, hm, hnc]))
      refine ⟨a * (W.φA ^ e') h₀, a • ((W.φD T₂) ^ e') m, Relay2.Pp_gen W T₂ c e' ha hmi, ?_, ?_⟩
      · rw [Relay2.mapA_smul, Relay2.map_φpow, hπz, Split.φpow_smulA, hφe, smul_smul, smul_smul]
      · rw [Relay2.mapA_smul, Relay2.map_φpow, hm, map_sub, Split.φpow_smulA, Split.φpow_smulA,
          smul_sub, smul_comm _ a, ← mul_smul, mul_comm]
        simp only [mul_smul]
  obtain ⟨θ, v, hv, h₁, h₂⟩ := key _ hx
  rw [hπι, smul_smul] at h₁
  have hθ : θ * letE (c + (e' : ZMod n)) = 0 := htf _ h₁.symm
  have hyl : (letE (c + (e' : ZMod n)) : LetA O n) • ((W.φD Y) ^ e') y = ((W.φD Y) ^ e') y :=
    PhiPowers.φD_pow_letter W Y c y (Relay2.InNΔi_letter W Y c hy) e'
  rw [← hyl, smul_smul, hθ, zero_smul, sub_zero] at h₂
  have hxv : (W.φA ^ e') g • x = v := inj _ _ (by rw [Relay2.mapA_smul]; exact h₂)
  rw [hxv]
  exact hv
end Formalism.MainNotions.UnusedSlot80.Split2
