-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.unitBasis_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:03:28.280799+00:00
-- url     : https://prove2.me/submissions/347af3a4-adff-475a-8221-e9d81466232b

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
    {I : BaseId W} {T Y : LocLat G Qp LL O}
variable {e : W.DD W.one} {ι : LatHom T.L Y.L} {π : LatHom Y.L W.one.L} {E : W.DD Y}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hU : UnitGen W e) (hcr : IsCrys PD W.one.ρ) : UnitBasis W e := by
  obtain ⟨hN, -, -, htor⟩ := hU
  have hb := W.N_base W.one hcr
  have he : e ∈ W.N W.one := by
    rw [hN]
    exact Submodule.mem_span_singleton_self e
  have hex : ∀ x : W.DD W.one, ∃ ε : W.EE, x = ε • e := by
    intro x
    refine hb.inductionOn x (fun x => ∃ ε : W.EE, x = ε • e) ⟨0, (zero_smul _ _).symm⟩ ?_ ?_ ?_
    · intro m
      have hm : (m : W.DD W.one) ∈ Submodule.span (LetA O n) {e} := by
        rw [← hN]
        exact m.2
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
      exact ⟨algebraMap (LetA O n) W.EE a, by rw [algebraMap_smul, ha, Submodule.subtype_apply]⟩
    · rintro s x ⟨ε, hε⟩
      exact ⟨s * ε, by rw [hε, mul_smul]⟩
    · rintro x₁ x₂ ⟨ε₁, h₁⟩ ⟨ε₂, h₂⟩
      exact ⟨ε₁ + ε₂, by rw [h₁, h₂, add_smul]⟩
  have hφinj : Function.Injective
      (LinearMap.toSpanSingleton (LetA O n) (↥(W.N W.one)) ⟨e, he⟩) := by
    intro a b hab
    have h' : (a - b) • e = 0 := by
      have h3 := congrArg Subtype.val hab
      simp only [LinearMap.toSpanSingleton_apply, Submodule.coe_smul] at h3
      rw [sub_smul, h3, sub_self]
    exact sub_eq_zero.1 (htor _ h')
  have hφsurj : Function.Surjective
      (LinearMap.toSpanSingleton (LetA O n) (↥(W.N W.one)) ⟨e, he⟩) := by
    intro m
    have hm : (m : W.DD W.one) ∈ Submodule.span (LetA O n) {e} := by
      rw [← hN]
      exact m.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    exact ⟨a, Subtype.ext (by simpa using ha)⟩
  let ψ := LinearEquiv.ofBijective _ ⟨hφinj, hφsurj⟩
  let g : ↥(W.N W.one) →ₗ[LetA O n] W.EE :=
    (Algebra.linearMap (LetA O n) W.EE).comp ψ.symm.toLinearMap
  have hψ : ψ.symm ⟨e, he⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    show (⟨e, he⟩ : ↥(W.N W.one)) =
      LinearMap.toSpanSingleton (LetA O n) (↥(W.N W.one)) ⟨e, he⟩ 1
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  have hg : g ⟨e, he⟩ = 1 := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, hψ, Algebra.linearMap_apply, map_one]
  have hLe : hb.lift g e = 1 := by
    have h4 := hb.lift_eq g ⟨e, he⟩
    rw [hg] at h4
    exact h4
  have hL : ∀ ε : W.EE, hb.lift g (ε • e) = ε := by
    intro ε
    rw [map_smul, hLe, smul_eq_mul, mul_one]
  intro x
  obtain ⟨ε, hε⟩ := hex x
  refine ⟨ε, hε, fun ε' hε' => ?_⟩
  rw [← hL ε', ← hε', hε, hL]
end Formalism.MainNotions.WachCoordinates.Br
