-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevE.hor_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:53:12.257567+00:00
-- url     : https://prove2.me/submissions/2114c36a-2f52-4718-a2b2-0b80b723d7e9

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_24.hex_92.Thm_Formalism_MainNotions_UnusedSlot80_LevE_levB_smul
import Theorems.hex_34.hex_64.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_vanish
import Theorems.hex_db.hex_7d.Thm_Formalism_MainNotions_UnusedSlot80_LevE_level_one_uniformizer_coeff_vanish
import Theorems.hex_13.hex_bf.Thm_Formalism_MainNotions_UnusedSlot80_LevE_chi_pow_ne
import Theorems.hex_83.hex_8c.Thm_Formalism_MainNotions_UnusedSlot80_LevE_vecB_letter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_64.hex_1a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_letter_of_Nl
import Theorems.hex_cd.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phi_trunc
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_9b.hex_ef.Thm_Formalism_MainNotions_UnusedSlot80_LevC_cmpD_sum
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_75.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____cc_4ec2a86900b2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable {W levB}
namespace Formalism.MainNotions.UnusedSlot80.LevE
theorem _root_.solution [IsDomain O] (Ti : Comparison₂ W levB) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (hTc : IsCrys PD T.ρ) (c' : ZMod n) {d : ℕ}
    (b : Fin d → W.DD T) (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T c' b) (sol : Fin d → ℕ → Fin d → LL)
    (hsol : ∀ k, Formalism.MainNotions.LiftingTheory.IsSol W T c' b 0 (sol k) ∧ sol k 0 = Pi.single k 1) (M κ : ℕ) (j : Fin d)
    {Hh : W.DD T} (hHh : IsHorTr W T b sol M κ j Hh) (hHN : Hh ∈ W.N T) :
    ∀ k : ℤ, k < (((PD.p - 1) * M : ℕ) : ℤ) → levB T c' 1 ⟨Hh, hHN⟩ k =
      if k = 0 then ((PD.p : LL) ^ κ) • cmpD W T (b j) else 0 := by
  obtain ⟨y, hy, hHe⟩ := hHh
  have hl : (letE c' : LetA O n) • Hh = Hh := by
    rw [hHe, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_comm, vecB_letter T c' b hb]
  have hx : (letE c' : LetA O n) • (⟨Hh, hHN⟩ : ↥(W.N T)) = ⟨Hh, hHN⟩ := Subtype.ext hl
  intro k hk
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · rw [if_neg (by omega), ← hx]; exact Ti.hneg T hTc c' _ k hneg
  · rw [if_pos rfl, ← Ti.hcmp T hTc c' ⟨Hh, hHN⟩, hx, ← Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hHN]
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h, mul_zero] at hk; exact absurd hk (by omega)
      · exact h
    have hH0 : Hh = ∑ m, (∑ r ∈ Finset.range M, W.π₀ ^ r * algebraMap O (LetA O n) (y r m)) • b m := by
      rw [hHe]
      have := Formalism.MainNotions.UnusedSlot80.ArcF.phi_trunc W T 0 M b y
      simpa using this
    rw [hH0, Formalism.MainNotions.UnusedSlot80.LevC.cmpD_sum W T c' _ b (fun m => (hb.1 m).1.1)
      (fun m => Formalism.MainNotions.UnusedSlot80.ArcF.letter_of_Nl W T c' (hb.1 m).2)]
    have hcc : ∀ m, PowerSeries.constantCoeff ((∑ r ∈ Finset.range M, W.π₀ ^ r *
        algebraMap O (LetA O n) (y r m)) c') = y 0 m := by
      intro m
      rw [Finset.sum_apply, map_sum, Finset.sum_eq_single 0]
      · simp [Pi.mul_apply]
      · intro r _ hr
        simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, show W.π₀ c' = W.π₀₁ from rfl,
          Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_cc hR, zero_pow hr, zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 hM) h
    simp only [hcc, hy 0 hM, (hsol j).2]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [Pi.single_apply, hm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [if_neg (by omega)]
    obtain ⟨x', hx'Δ, hx'e⟩ := (hsol j).1 M κ y hy
    rw [← hHe, smul_zero, sub_zero] at hx'e
    have hγ : W.γD T W.gam Hh = Hh + W.π₀ ^ M • x' := by
      rw [← hx'e]; show W.γ T Hh = Hh + (W.γ T Hh - Hh); abel
    have hx'N : x' ∈ W.N T := hx'Δ.1.1
    have hγN : W.γD T W.gam Hh ∈ W.N T := by
      rw [hγ]; exact (W.N T).add_mem hHN ((W.N T).smul_mem _ hx'N)
    have e1 : (⟨W.γD T W.gam Hh, hγN⟩ : ↥(W.N T)) = ⟨Hh, hHN⟩ + W.π₀ ^ M • (⟨x', hx'N⟩ : ↥(W.N T)) :=
      Subtype.ext (by simp [hγ])
    have h1 := Ti.hΓ T hTc c' ⟨Hh, hHN⟩ hγN k
    have hx'l : (letE c' : LetA O n) • (⟨x', hx'N⟩ : ↥(W.N T)) = ⟨x', hx'N⟩ :=
      Subtype.ext (Formalism.MainNotions.UnusedSlot80.ArcF.letter_of_Nl W T c' hx'Δ.2)
    have hLB : LB 0 (levB T c' 1 ⟨x', hx'N⟩) := fun k hk => by
      rw [← hx'l]; exact Ti.hneg T hTc c' _ k hk
    have hvan := smulS_vanish hLB (level_one_uniformizer_coeff_vanish hR c' M) k hk
    simp only [e1, map_add, Pi.add_apply, levB_smul W levB Ti.hEq Ti.hsupp, hvan, add_zero] at h1
    have h2 : ((algebraMap O LL (W.χΓ W.gam : O)) ^ k - 1) • levB T c' 1 ⟨Hh, hHN⟩ k = 0 := by
      rw [sub_smul, ← h1, one_smul, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (chi_pow_ne hH hCA T hTc c' k hpos))
end Formalism.MainNotions.UnusedSlot80.LevE
