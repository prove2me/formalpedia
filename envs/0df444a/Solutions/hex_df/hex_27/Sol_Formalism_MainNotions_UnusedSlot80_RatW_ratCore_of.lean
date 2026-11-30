-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.RatW.ratCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:26:12.141749+00:00
-- url     : https://prove2.me/submissions/8669356f-c393-4e65-b2ff-3d3cea7043ef

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
import Theorems.hex_1a.hex_98.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_Cop_symm
import Theorems.hex_77.hex_dd.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_Cop_pow
import Theorems.hex_a9.hex_49.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_crt_prod
import Theorems.hex_4b.hex_1b.Thm_Formalism_MainNotions_UnusedSlot80_RatW_exps
import Theorems.hex_56.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_RatW_letE_idem
import Theorems.hex_e9.hex_b7.Thm_Formalism_MainNotions_UnusedSlot80_RatW_cop_ps
import Theorems.hex_ff.hex_e1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_RatW_cop____ps_97ce0e88aee9
import Theorems.hex_52.hex_eb.Thm_Formalism_MainNotions_UnusedSlot80_RatW_local_inputs_from_literature
import Theorems.hex_ea.hex_64.Thm_P2M_Formalism_MainNotions_UnusedSlot80_RatW_loc____89b4f9778686
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d9.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_KF_psUnitE_of
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_9d.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_prod
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_b6.hex_8e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_UPi
import Theorems.hex_ae.hex_fa.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_pow_cancel
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_07.hex_ba.Thm_Formalism_MainNotions_WachCoordinates_Br_p_ne_zero_O
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_0e.hex_87.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi____8407c50ce5f6
import Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.UnusedSlot80.RatW
theorem _root_.solution [IsDomain O] [NeZero n] (W : LocWach PD LL O v n) (hR : ToolsR.RingP W)
    (hT : Formalism.MainNotions.WachCoordinates.ToolsAlg W)
    (hw : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1)) (hπ : W.π₀ ∈ W.AΔ) :
    CutU.RATCore W := by
  intro _hA _hp A a e E₀ E hE₀ hE f hf hsLoc h0
  obtain ⟨u0, hu0, hf'⟩ := hf
  have hp0 := Formalism.MainNotions.WachCoordinates.Br.p_ne_zero_O W
  have hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0 := fun c h => (mul_eq_zero.1 h).resolve_left hp0
  have h6 : ∃ w : (LetA O n)ˣ, W.φA W.π₀ = (w : LetA O n) * W.π₀ * (W.π₀ + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1) := by
    obtain ⟨u, hu, hφ⟩ := hT.1
    exact ⟨hu.unit, by rw [hu.unit_spec]; exact hφ⟩
  set N : ℕ → ℕ := fun s => ((A.Hs a e s : ℤ) + E s).toNat with hNdef
  let U : ↥W.AΔ := ⟨letE a * u0, W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W a) hu0⟩
  let fac : Option ℕ → ↥W.AΔ := fun o => match o with
    | none => (⟨W.π₀, hπ⟩ : ↥W.AΔ) ^ E₀
    | some s => (⟨ps W s, ps_mem W hπ s⟩ : ↥W.AΔ) ^ N s
  have hnone : none ∉ (Finset.range e).image some := by simp
  have hc : ∀ i ∈ insert none ((Finset.range e).image some), ∀ j ∈ insert none ((Finset.range e).image some),
      i ≠ j → Cop ((PD.p : ℕ) : ↥W.AΔ) (fac i) (fac j) := by
    intro i _ j _ hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some t => exact Cop.pow (cop_π₀_ps W hT hw hπ t) E₀ (N t)
    | some s, none => exact (Cop.pow (cop_π₀_ps W hT hw hπ s) E₀ (N s)).symm
    | some s, some t =>
      have hst : s ≠ t := fun h => hij (h ▸ rfl)
      exact Cop.pow (cop_ps W hR hπ s t hst) (N s) (N t)
  have hd : ∀ i ∈ insert none ((Finset.range e).image some),
      ∃ k : ℕ, ∃ α : ↥W.AΔ, ((PD.p : ℕ) : ↥W.AΔ) ^ k * U = fac i * α := by
    intro i hi
    match i with
    | none =>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hE₀ with h00 | h01
      · exact ⟨0, U, by simp [fac, h00]⟩
      · obtain ⟨k, α, hα, heq⟩ := loc_π₀ W hπ hf' (h0 h01)
        exact ⟨k, ⟨α, hα⟩, Subtype.ext (by simpa [fac, U, h01] using heq)⟩
    | some s =>
      have hs : s < e := by simpa using hi
      obtain ⟨k, α, hα, heq⟩ := local_inputs_from_literature W hs (hE s hs) hπ hf' (hsLoc s hs)
      exact ⟨k, ⟨α, hα⟩, Subtype.ext (by simpa [fac, U, hNdef] using heq)⟩
  obtain ⟨K, γ, hK⟩ := crt_prod _ fac hc hd
  rw [Finset.prod_insert hnone, Finset.prod_image (fun x _ y _ h => Option.some_injective _ h)] at hK
  set g : LetA O n := W.π₀ ^ E₀ * ∏ s ∈ Finset.range e, ps W s ^ N s with hgdef
  have hKA : ((PD.p : ℕ) : LetA O n) ^ K * (letE a * u0) = g * (γ : LetA O n) := by
    have := congrArg Subtype.val hK
    simpa [fac, U, hgdef] using this
  have hg : SatW.UPi PD.p g :=
    ((SatW.UPi_π₀ W hw).pow E₀).mul (SatW.UPi.prod _ _ fun s _ => (SatW.UPi_qpow W hw h6 s).pow (N s))
  obtain ⟨γ', hγ'⟩ := SatW.dvd_of_UPi hO hg K (γ : LetA O n) (letE a * u0) hKA
  have hU : letE a * u0 = g * γ' := SatW.p_pow_cancel hO K (by rw [hKA, hγ']; ring)
  have hγ'Δ : γ' ∈ W.AΔ := SatW.mem_AΔ_of_p_pow W hO K (hγ' ▸ γ.2)
  refine ⟨f, 0, (add_zero f).symm, ⟨γ', hγ'Δ, ?_⟩, ⟨0, W.AΔ.zero_mem, by simp⟩⟩
  set D' : LetA O n := ∏ s ∈ Finset.range e, ps W s ^ (A.Hs a e s - (-(E s)).toNat) with hD'
  have hPU := KF.psUnitE_of W hR hT
  have hD'u : IsUnit (algebraMap (LetA O n) W.EE D') := by
    rw [hD', map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one
      fun s _ => by rw [map_pow]; exact (hPU s).pow _
  have hΛ : abelian₂ W A a e = D' * ∏ s ∈ Finset.range e, ps W s ^ (-(E s)).toNat := by
    unfold abelian₂
    rw [hD', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    rw [← pow_add, ← (exps (E s) (A.Hs a e s) (hE s hs').1 (hE s hs').2).2.2.2]
  have hgN : ∏ s ∈ Finset.range e, ps W s ^ N s = D' * ∏ s ∈ Finset.range e, ps W s ^ (E s).toNat := by
    rw [hD', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    rw [← pow_add, hNdef]
    simp only
    rw [← (exps (E s) (A.Hs a e s) (hE s hs').1 (hE s hs').2).2.1]
  have hle : letE a * (g * γ') = g * γ' := by rw [← hU, ← mul_assoc, letE_idem]
  apply hD'u.mul_left_cancel
  rw [← mul_assoc, ← map_mul, ← hΛ, hf', mul_one, hU, ← map_mul, ← hle, hgdef, hgN]
  congr 1
  ring
end Formalism.MainNotions.UnusedSlot80.RatW
