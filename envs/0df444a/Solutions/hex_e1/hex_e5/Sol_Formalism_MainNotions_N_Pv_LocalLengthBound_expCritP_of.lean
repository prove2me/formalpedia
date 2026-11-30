-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.expCritP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:51:34.569258+00:00
-- url     : https://prove2.me/submissions/a810c3df-64fd-4004-b1e9-b991506eb3ba

import Mathlib
import Definitions.hex_0d.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepPhiCmp
import Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
import Definitions.hex_b3.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExpCritPOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0c.hex_28.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_dvd_of_dg
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_06.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_X_pow
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_59.hex_a0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Wd_dvd_of_dvd_image
import Theorems.hex_53.hex_c8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_at0Hom_apply
import Theorems.hex_04.hex_1f.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_evalZero_C
import Theorems.hex_8e.hex_26.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_evalZero_X_eq_pi0
import Theorems.hex_bc.hex_7e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_evalZero_mul
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_52.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRules_of
import Theorems.hex_f9.hex_aa.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gam_of_tie
import Theorems.hex_bf.hex_df.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_indep_phi_cmp
import Theorems.hex_11.hex_c2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_smulA
import Theorems.hex_91.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_unique
import Theorems.hex_6d.hex_de.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_zero
import Theorems.hex_88.hex_9a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_letter_phi
import Theorems.hex_bc.hex_87.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_phi_exp
import Theorems.hex_54.hex_c1.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pullJ_exp
import Theorems.hex_92.hex_88.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_pow_cancel
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_5b.hex_6c.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__D_smulA_308cfdd6df7d
import Theorems.hex_8f.hex_cf.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL__D_smulA_af20ba8b4216
import Theorems.hex_36.hex_88.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_fd__Di_4164dfea1e6b
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_ba.hex_b3.Thm_P2M_Formalism_MainNotions_WachCoordinates__D_smulA_f04494b12ada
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O]
    [Algebra Zl Ai] {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW}
    {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (hA : Formalism.MainNotions.LiftingTheory.CaseA W) [IsDomain O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hinj : Function.Injective (algebraMap O LL))
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (hFr : IsFractionRing O LL)
    (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hD : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hB : Formalism.MainNotions.RamifiedCoefficientChains.Sh.BasTool W) (C : CmpTie W E ιdR p1 tS zS)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} (h4W : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt) :
    ∀ (T : LocLat G Qp LL O), IsCrys PD T.ρ → ∀ (i : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∀ (x : W.DD T) (d : ℤ → T.V ⊗[Qp] BdR), Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x →
        Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ x d →
        ((∃ k : ℕ, Formalism.MainNotions.LiftingTheory.qp W ^ k • x ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (i - 1) 1) →
          (x ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (i - 1) 1 ↔ ∀ k : ℤ, k < 0 → d k = 0)) := by
  intro T hT i ζ hζ x d hDL hd ⟨k, hk⟩
  have hs : W.s = 1 := hA.2.1
  have hfin : Module.finrank K₀ K = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId K₀ K) hA.1).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have h9T := ((h9 T hT) hs hA.2.2).2.2 hfin
  have hring : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W := h9T.1
  have hmod := h9T.2
  obtain ⟨hN, hAg⟩ := gam_of_tie W hs C
  obtain ⟨-, hval, hAdd, -, -, -, -⟩ := expRules_of W h4 hN hAg hA T hT i ζ hζ
  constructor
  · intro hx
    obtain ⟨d', hd', hn'⟩ := pullJ_exp W hA h4 C h4W T hT i hζ x hx
    rw [isExp_unique W T i ζ hd hd']
    exact hn'
  · intro hneg
    obtain ⟨⟨e, he⟩, hB2⟩ := hB hA T hT (i - 1)
    have hi1 : i - 1 + ((1 : ℕ) : ZMod n) = i := by push_cast; ring
    have hqΔ : ∀ δ ∈ W.DelF, W.γA δ (Formalism.MainNotions.LiftingTheory.qp W) = Formalism.MainNotions.LiftingTheory.qp W := by
      intro δ hδ
      simp only [Formalism.MainNotions.LiftingTheory.qp, map_add, map_natCast, hring.1 δ hδ]
    have hDLy : Formalism.MainNotions.CrystallineLiftingInputs.DL W T (i - 1 + ((1 : ℕ) : ZMod n)) (Formalism.MainNotions.LiftingTheory.qp W ^ k • x) := by
      rw [hi1]
      refine ⟨by rw [smul_comm, hDL.1], fun δ hδ => ?_⟩
      rw [RL.γD_smulA, map_pow, hqΔ δ hδ, hDL.2 δ hδ]
    obtain ⟨a, ha, -⟩ := (hB2 _ e he 1).1 _ hk hDLy

    have hE : ∀ m, ∃ Em : ℤ → T.V ⊗[Qp] BdR,
        Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ (((W.φD T) ^ 1) (e m)) Em ∧ (∀ j : ℤ, j < 0 → Em j = 0) ∧
          Em 0 = ιV PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V)
            (W.cmp T ⟨e m, (he.1 m).1⟩)) := by
      intro m
      rw [pow_one]
      exact phi_exp W hs C h4W T hT i hζ (e m) (he.1 m).1 (he.1 m).2.1
    choose Em hEx hEn hE0 using hE
    have hsumExp : ∀ s : Finset (Fin (Module.finrank LL T.V)),
        Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ (∑ m ∈ s, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a m) • ((W.φD T) ^ 1) (e m))
          (∑ m ∈ s, smulS (W.lev i ζ (Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a m))) (Em m)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact isExp_zero W T i ζ
      | insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm]
        exact hAdd _ _ _ _ (isExp_smulA W T i ζ (hEx m) _) ih
    have hy := hsumExp Finset.univ
    rw [← ha] at hy
    have heq := isExp_unique W T i ζ (isExp_smulA W T i ζ hd (Formalism.MainNotions.LiftingTheory.qp W ^ k)) hy
    obtain ⟨u, hu, hlq⟩ := (expRing_of W hring hA i ζ hζ).1
    have hdLB : LB 0 d := fun j hj => hneg j hj

    let Fil : ℤ → Submodule LL (T.V ⊗[Qp] BdR) := fun a => if a ≤ 0 then ⊤ else ⊥
    have hFa : Antitone Fil := by
      intro a b hab
      by_cases hb : b ≤ 0
      · rw [show Fil a = ⊤ from if_pos (le_trans hab hb), show Fil b = ⊤ from if_pos hb]
      · rw [show Fil b = ⊥ from if_neg hb]; exact bot_le
    haveI := fd_ιDi W hA hD T hT i
    have hDLφ : ∀ m, Formalism.MainNotions.CrystallineLiftingInputs.DL W T i (((W.φD T) ^ 1) (e m)) := by
      intro m
      rw [pow_one]
      refine ⟨Formalism.MainNotions.N.Pv.LocalLengthBound.letter_phi W T i (he.1 m).2.1, fun δ hδ => ?_⟩
      rw [← W.φγ_comm, (he.1 m).2.2 δ hδ]
    have hEmem : ∀ m j, Em m j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ⊓ Fil (-j) := by
      intro m j
      refine Submodule.mem_inf.2 ⟨hval _ _ (hDLφ m) (hEx m) j, ?_⟩
      by_cases hj : j < 0
      · rw [hEn m j hj]; exact Submodule.zero_mem _
      · rw [show Fil (-j) = ⊤ from if_pos (by omega)]; exact Submodule.mem_top
    have h₁ : Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ⊓ Fil 1 = ⊥ := by
      rw [show Fil 1 = ⊥ from if_neg (by norm_num), inf_bot_eq]
    have hind : ∀ c : Fin (Module.finrank LL T.V) → LL,
        (∀ j, ∑ m, c m • Em m j ∈ Fil (-j + 1)) → c = 0 := by
      intro c hc
      have h0 := hc 0
      rw [show Fil (-(0 : ℤ) + 1) = ⊥ from if_neg (by norm_num), Submodule.mem_bot] at h0
      apply indep_phi_cmp W inferInstance hFr hring T (h3 T hT) hmod (i - 1) e he c
      rw [← h0]
      exact Finset.sum_congr rfl fun m _ => by rw [hE0 m]
    have hdg : ∀ j : ℤ, ∑ m, smulS (W.lev i ζ (Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a m))) (Em m) j ∈
        Fil ((k : ℤ) - j) := by
      intro j
      have e1 := congrFun heq j
      rw [Finset.sum_apply] at e1
      rw [← e1]
      by_cases hj : j < k
      · have h0 : smulS (W.lev i ζ (Formalism.MainNotions.LiftingTheory.qp W ^ k)) d j = 0 := by
          rw [map_pow, hlq, mul_pow, mul_comm, smulS_mul hdLB, smulS_X_pow (LB_smulS hdLB _)]
          exact LB_smulS hdLB _ _ (by omega)
        rw [h0]; exact Submodule.zero_mem _
      · rw [show Fil ((k : ℤ) - j) = ⊤ from if_pos (by omega)]; exact Submodule.mem_top
    have hdvd := MC.dvd_of_dg hFa (Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i) 1 h₁ hEmem hind k _ hdg

    let ψ : PowerSeries O →+* PowerSeries LL := (W.lev i ζ).toRingHom.comp (at0Hom W hring)
    have hψa : ∀ f, ψ f = W.lev i ζ (Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W f) := fun f => by
      show W.lev i ζ (at0Hom W hring f) = _
      rw [at0Hom_apply]
    have hψC : ∀ o : O, ψ (PowerSeries.C o) = PowerSeries.C (algebraMap O LL o) := by
      intro o
      rw [hψa, evalZero_C, AlgHom.commutes, PowerSeries.algebraMap_apply]
    have hqpe : W.π₀ + algebraMap O (LetA O n) ((PD.p : ℕ) : O) = Formalism.MainNotions.LiftingTheory.qp W := by
      rw [map_natCast]; rfl
    have hψ : ψ (PowerSeries.X + PowerSeries.C ((PD.p : ℕ) : O)) = PowerSeries.X * u := by
      rw [hψa, ← at0Hom_apply W hring, map_add, at0Hom_apply, at0Hom_apply, evalZero_X_eq_pi0 W hring, evalZero_C,
        hqpe, hlq, mul_comm]
    have hdiv : ∀ m, (PowerSeries.X + PowerSeries.C ((PD.p : ℕ) : O)) ^ k ∣ a m := fun m =>
      Wd.dvd_of_dvd_image hinj ((PD.p : ℕ) : O) ψ hψC u hu hψ hlm k (a m)
        (by rw [hψa]; exact hdvd m)
    choose g hg using hdiv
    have hat0 : ∀ m, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a m) =
        Formalism.MainNotions.LiftingTheory.qp W ^ k * Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (g m) := by
      intro m
      rw [hg m, evalZero_mul W hring, ← at0Hom_apply W hring
        ((PowerSeries.X + PowerSeries.C ((PD.p : ℕ) : O)) ^ k), map_pow, map_add, at0Hom_apply,
        at0Hom_apply, evalZero_X_eq_pi0 W hring, evalZero_C, hqpe]
    have hx' : Formalism.MainNotions.LiftingTheory.qp W ^ k • x = Formalism.MainNotions.LiftingTheory.qp W ^ k •
        ∑ m, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (g m) • ((W.φD T) ^ 1) (e m) := by
      rw [ha, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [hat0 m, mul_smul]
    rw [qp_pow_cancel W hring T k hx']
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨e m, ⟨(he.1 m).1, (he.1 m).2⟩, rfl⟩)
end Formalism.MainNotions.N.Pv.LocalLengthBound
