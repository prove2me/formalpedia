-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.AdM.adaptBas_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:58:59.979155+00:00
-- url     : https://prove2.me/submissions/cfb17a93-54c8-4c67-b728-557efb1448cc

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_ed.hex_b0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_refine
import Theorems.hex_5f.hex_1d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_chain
import Theorems.hex_0b.hex_f8.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__apply_feca4838ab60
import Theorems.hex_3d.hex_2f.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__inj_5241f0b8e71e
import Theorems.hex_84.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_FF
import Theorems.hex_3a.hex_15.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_FF_sat
import Theorems.hex_5e.hex_ba.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_FF_mono
import Theorems.hex_2d.hex_b6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_card_FF
import Theorems.hex_ae.hex_63.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdL_frame_of_isBas
import Theorems.hex_3d.hex_c3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdL_isBas_change
import Theorems.hex_64.hex_cb.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdL_cmpD_sumO
import Theorems.hex_18.hex_54.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdM_filLev_anti
import Theorems.hex_63.hex_cc.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdM_filLev_zero_high
import Theorems.hex_67.hex_9a.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdM_ring_clauses_at_uniformizer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_77.hex_34.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_filDim_of
import Theorems.hex_e9.hex_30.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_eta_lt
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_b6.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_basTool_of
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_b3.hex_e3.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_dv_single
import Theorems.hex_72.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_frame_basis
import Theorems.hex_32.hex_5a.Thm_Formalism_MainNotions_UnusedSlot80_LevC_tau_over
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_e5.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_chain
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_bb.hex_3c.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__c81dfb4865c4
import Theorems.hex_c4.hex_c4.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumps__f42f61c5043e
import Theorems.hex_3a.hex_08.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR__V_inj_57facd921fe2
import Theorems.hex_97.hex_e6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF__V_inj_e7ee51ac71b5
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
open Classical Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdM
open Module Submodule Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.AdM
theorem _root_.solution (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hV : Formalism.MainNotions.WachCoordinates.Br.ValRing (LL := LL) O v) : AdaptBas W := by
  intro d T₁ T₂ F b S η m hS i hi
  have hie : (i.val + d) % 2 = 0 := (Finset.mem_filter.1 hi).2
  have hCA : Formalism.MainNotions.LiftingTheory.CaseA W := hS.1
  have hT : IsCrys PD T₂.ρ := hS.2.2.2.2.2.1.2.1
  obtain ⟨hdom, hdvr, hfr⟩ := hS.2.2.2.1
  have := hdom; have := hdvr; have := hfr
  have hR9 := ring_clauses_at_uniformizer W h9 hCA T₂ hT
  have hηb := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_eta_lt W hS i

  obtain ⟨e, he⟩ := (Formalism.MainNotions.RamifiedCoefficientChains.Sh.basTool_of W h9 hCA T₂ hT (i - 1)).1
  have hfr' := AdL.frame_of_isBas W hR9 T₂ (i - 1) e he
  have hfin1 : finrank K₀ K = 1 := by
    have := (LinearEquiv.ofBijective (Algebra.linearMap K₀ K) hCA.1).finrank_eq
    rw [Module.finrank_self] at this
    exact this.symm
  obtain ⟨-, -, h9'⟩ := h9 T₂ hT hCA.2.1 hCA.2.2
  have hmod := (h9' hfin1).2
  obtain ⟨hli0, hsp0⟩ := Formalism.MainNotions.UnusedSlot80.ArcF.frame_basis W hCA.2.1 hV T₂ (h3 T₂ hT)
    (h5 T₂ _ _ hT (Formalism.MainNotions.N.Pv.LocalLengthBound.rk_jumpsLet₂ W hE hC hQ hS)) hmod (i - 1) 1 e hfr'
  let w : Fin (finrank LL T₂.V) → T₂.V ⊗[Qp] BdR := fun k =>
    ιV PD (LL := LL) (V := T₂.V) (Formalism.MainNotions.ArcLiftingSetup.dv W T₂ 1 e (Pi.single k 1))
  have hliw : LinearIndependent LL w :=
    hli0.map' (ιV PD (LL := LL) (V := T₂.V)) (LinearMap.ker_eq_bot.2 Formalism.MainNotions.UnusedSlot80.LevR.ιV_inj)
  let Ψ := Fintype.linearCombination LL w
  have hΨ : ∀ y, Ψ y = ∑ k, y k • w k := fun y => Fintype.linearCombination_apply LL w y
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    funext k
    exact Fintype.linearIndependent_iff.1 hliw y (by rw [← hΨ]; exact hy) k
  have hFilR : ∀ u, Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 u ≤ LinearMap.range Ψ := by
    intro u z hz
    obtain ⟨y, ⟨x, ⟨-, hxD⟩, rfl⟩, rfl⟩ := hz
    have hxD' : x ∈ DcrisL PD T₂.ρ (W.emb (i - 1 + ((1 : ℕ) : ZMod n))) := by
      rw [show i - 1 + ((1 : ℕ) : ZMod n) = i by push_cast; ring]; simpa using hxD
    rw [← hsp0, mem_span_range_iff_exists_fun] at hxD'
    obtain ⟨c, hc⟩ := hxD'
    refine ⟨c, ?_⟩
    rw [hΨ]
    simp only [w, ← map_smul, ← map_sum, hc]
    simp

  let Gs : ℤ → Submodule LL (Fin (finrank LL T₂.V) → LL) := fun u => (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 u).comap Ψ
  have hGfin : ∀ u, finrank LL (Gs u) = finrank LL (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 u) := by
    intro u
    have hmap : (Gs u).map Ψ = Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 u := by
      rw [Submodule.map_comap_eq, inf_eq_right.2 (hFilR u)]
    rw [← hmap]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ψ hΨinj (Gs u))
  have hGanti : Antitone Gs := fun a b hab => Submodule.comap_mono (filLev_anti W T₂ i hab)

  let Fch : ℕ → Submodule O (Fin (finrank LL T₂.V) → O) := fun k => AdB.FF (O := O) (Gs (-(η : ℤ) + k))
  obtain ⟨b', hb'⟩ := AdB.chain (Pi.basisFun O (Fin (finrank LL T₂.V))) Fch
    (fun k => AdB.FF_mono (hGanti (by push_cast; omega))) (fun k => AdB.FF_sat _) (2 * η + 1)
  let Sset : ℤ → Finset (Fin (finrank LL T₂.V)) := fun u =>
    Finset.univ.filter fun j => b' j ∈ AdB.FF (O := O) (Gs u)
  have hcard : ∀ u : ℤ, -(η : ℤ) ≤ u → u ≤ η + 1 →
      (Sset u).card = finrank LL (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 u) := by
    intro u h1 h2
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, u = -(η : ℤ) + k := ⟨(u + η).toNat, by omega⟩
    rw [← hGfin]
    exact (AdB.card_FF (Gs _) b' (hb' k (by omega))).symm
  have hSanti : ∀ u u', u ≤ u' → Sset u' ⊆ Sset u := fun u u' h j hj => by
    simp only [Sset, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, AdB.FF_mono (hGanti h) hj.2⟩

  have hbot : Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 ((η : ℤ) + 1) = ⊥ := by
    refine filLev_zero_high W hCA.1 T₂ i η (fun τ hτ a ha => ?_) _ (by omega)
    have hw := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_jumps₂ W hE hC hQ hS i τ hτ a ha
    unfold JumpWinS at hw
    rw [if_pos hie] at hw
    simp only [Set.mem_union, Set.mem_Icc] at hw
    push_cast at hw
    omega
  have hFF_top : ∀ j, j ∉ Sset ((η : ℤ) + 1) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    rw [AdB.mem_FF] at hj'
    have h0 : Ψ (AdB.toLLι (LL := LL) (b' j)) ∈ (⊥ : Submodule LL (T₂.V ⊗[Qp] BdR)) := by
      rw [← hbot]; exact hj'
    rw [Submodule.mem_bot] at h0
    have h1 : AdB.toLLι (LL := LL) (b' j) = AdB.toLLι (LL := LL) (0 : Fin (finrank LL T₂.V) → O) := by
      rw [map_zero]; exact hΨinj (h0.trans (map_zero Ψ).symm)
    exact b'.ne_zero j (AdB.toLLι_inj h1)

  let L := Sset (-(η : ℤ))
  have hmr : L.card ≤ finrank LL T₂.V := by
    simpa using Finset.card_le_univ L
  let lev : Fin (finrank LL T₂.V) → ℤ := fun j =>
    if h : ((Finset.Icc (-(η : ℤ)) η).filter fun u => j ∈ Sset u).Nonempty then
      ((Finset.Icc (-(η : ℤ)) η).filter fun u => j ∈ Sset u).max' h else -(η : ℤ)
  have hlev : ∀ j ∈ L, (-(η : ℤ) ≤ lev j ∧ lev j ≤ η) ∧
      ∀ u, -(η : ℤ) ≤ u → u ≤ η + 1 → (j ∈ Sset u ↔ u ≤ lev j) := by
    intro j hj
    have hne : ((Finset.Icc (-(η : ℤ)) η).filter fun u => j ∈ Sset u).Nonempty :=
      ⟨-(η : ℤ), Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hj⟩⟩
    have hl : lev j = ((Finset.Icc (-(η : ℤ)) η).filter fun u => j ∈ Sset u).max' hne := dif_pos hne
    have hmem := Finset.max'_mem _ hne
    rw [hl]
    obtain ⟨hIcc, hjS⟩ := Finset.mem_filter.1 hmem
    refine ⟨Finset.mem_Icc.1 hIcc, fun u hu1 hu2 => ⟨fun hju => ?_, fun hle => hSanti _ _ hle hjS⟩⟩
    by_cases hu : u ≤ η
    · exact Finset.le_max' _ u (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hu1, hu⟩, hju⟩)
    · exfalso
      obtain rfl : u = (η : ℤ) + 1 := by omega
      exact hFF_top j hju

  have hLc : Lᶜ.card = finrank LL T₂.V - L.card := by rw [Finset.card_compl, Fintype.card_fin]
  let eL := L.orderEmbOfFin (rfl : L.card = L.card)
  let eC := Lᶜ.orderEmbOfFin hLc
  let fσ : Fin (finrank LL T₂.V) → Fin (finrank LL T₂.V) := fun t =>
    if h : (t : ℕ) < L.card then eL ⟨t, h⟩ else eC ⟨t - L.card, by have := t.2; omega⟩
  have hfσinj : Function.Injective fσ := by
    intro t t' h
    simp only [fσ] at h
    split_ifs at h with h1 h2 h2
    · have h3 := eL.injective h
      ext; simpa using congrArg Fin.val h3
    · exfalso
      have h3 := L.orderEmbOfFin_mem rfl ⟨t, h1⟩
      have h4 := Lᶜ.orderEmbOfFin_mem hLc ⟨t' - L.card, by have := t'.2; omega⟩
      rw [← h] at h4
      exact (Finset.mem_compl.1 h4) h3
    · exfalso
      have h3 := Lᶜ.orderEmbOfFin_mem hLc ⟨t - L.card, by have := t.2; omega⟩
      have h4 := L.orderEmbOfFin_mem rfl ⟨t', h2⟩
      rw [h] at h3
      exact (Finset.mem_compl.1 h3) h4
    · have h3 := eC.injective h
      have h4 := congrArg Fin.val h3
      simp only at h4
      ext; omega
  let σ := Equiv.ofBijective fσ (Finite.injective_iff_bijective.1 hfσinj)
  let b'' := b'.reindex σ.symm
  have hb'' : ∀ t, b'' t = b' (fσ t) := fun t => by
    simp [b'', Basis.reindex_apply, σ]
  have hσL : ∀ j : Fin L.card, fσ (Fin.castLE hmr j) = eL j := fun j => by
    simp [fσ, j.2]
  have hLj : ∀ j : Fin L.card, eL j ∈ L := fun j => L.orderEmbOfFin_mem rfl j
  refine ⟨fun t => ∑ k, b'' t k • e k, L.card, fun j => lev (eL j),
    AdL.isBas_change W hR9 T₂ (i - 1) e he b'', ?_, hmr, fun j => (hlev _ (hLj j)).1, ?_, ?_⟩
  ·
    obtain ⟨τ, hτ, -⟩ := Formalism.MainNotions.UnusedSlot80.LevC.tau_over W hCA.1 i
    have hFD := (Formalism.MainNotions.N.Pv.LocalLengthBound.filDim_of W hQ hCA T₂ hT i τ hτ).2 (-(η : ℤ)) ((η : ℤ) + 1) (by omega)
    rw [hbot, finrank_bot, Finset.Ico_add_one_right_eq_Icc] at hFD
    have hm := hS.2.2.2.2.2.2.2.1 i τ hτ
    have hc := hcard (-(η : ℤ)) le_rfl (by omega)
    have : (L.card : ℤ) ≤ m := by
      show ((Sset (-(η : ℤ))).card : ℤ) ≤ m
      rw [hc]; push_cast at hFD; linarith
    exact_mod_cast this
  ·
    intro j hj
    have he' : (∑ k, b'' (Fin.castLE hmr j) k • e k) = ∑ k, b'' (Fin.castLE hmr j) k • e k := rfl
    have hv : ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) (W.cmp T₂ ⟨_, hj⟩)) =
        Ψ (AdB.toLLι (LL := LL) (b'' (Fin.castLE hmr j))) := by
      rw [← Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T₂ hj, AdL.cmpD_sumO W T₂ _ e (fun k => (he.1 k).1), hΨ,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, AdB.toLLι_apply]
      simp only [w, Formalism.MainNotions.UnusedSlot80.ArcF.dv_single, pow_one]
    rw [hv]
    have hmemS : eL j ∈ Sset (lev (eL j)) :=
      ((hlev _ (hLj j)).2 (lev (eL j)) (hlev _ (hLj j)).1.1 (by have := (hlev _ (hLj j)).1.2; omega)).2 le_rfl
    have hFFm : b'' (Fin.castLE hmr j) ∈ AdB.FF (O := O) (Gs (lev (eL j))) := by
      rw [hb'', hσL]; exact (Finset.mem_filter.1 hmemS).2
    exact hFFm
  ·
    intro τ hτ
    have hFDτ := (Formalism.MainNotions.N.Pv.LocalLengthBound.filDim_of W hQ hCA T₂ hT i τ hτ).2
    have hmult : ∀ x : ℤ, multV PD T₂.ρ τ x =
        (finrank LL (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 x) : ℤ) - finrank LL (Formalism.MainNotions.WachCoordinates.FilLev W T₂ i 0 (x + 1)) := by
      intro x
      rw [hFDτ x (x + 1) (by omega), Finset.Ico_add_one_right_eq_Icc, Finset.Icc_self, Finset.sum_singleton]
    have hsumL : ∑ j : Fin L.card, (((b i + S : ℕ) : ℤ) + lev (eL j)) =
        ∑ x ∈ L, (((b i + S : ℕ) : ℤ) + lev x) := by
      have h1 := Finset.sum_map (Finset.univ : Finset (Fin L.card)) eL.toEmbedding
        (fun x => (((b i + S : ℕ) : ℤ) + lev x))
      have h2 : (Finset.univ : Finset (Fin L.card)).map eL.toEmbedding = L :=
        Finset.map_orderEmbOfFin_univ L rfl
      rw [h2] at h1
      exact h1.symm
    have hmaps : ∀ x ∈ L, lev x ∈ Finset.Icc (-(η : ℤ)) η := fun x hx => Finset.mem_Icc.2 (hlev x hx).1
    rw [hsumL, ← Finset.sum_fiberwise_of_maps_to hmaps]
    unfold Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum
    apply le_of_eq
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.1 hy).2]), Finset.sum_const, nsmul_eq_mul]
    have hfib : L.filter (fun y => lev y = x) = Sset x \ Sset (x + 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hyL, hyx⟩
        refine ⟨((hlev y hyL).2 x hx1 (by omega)).2 (le_of_eq hyx.symm), fun h => ?_⟩
        have := ((hlev y hyL).2 (x + 1) (by omega) (by omega)).1 h
        omega
      · rintro ⟨hyx, hyx1⟩
        have hyL : y ∈ L := hSanti _ _ hx1 hyx
        refine ⟨hyL, ?_⟩
        have a1 := ((hlev y hyL).2 x hx1 (by omega)).1 hyx
        have a2 : ¬ (x + 1 ≤ lev y) := fun h => hyx1 (((hlev y hyL).2 (x + 1) (by omega) (by omega)).2 h)
        omega
    rw [hfib, Finset.card_sdiff_of_subset (hSanti _ _ (by omega)),
      Nat.cast_sub (Finset.card_le_card (hSanti _ _ (by omega))), hcard x hx1 (by omega),
      hcard (x + 1) (by omega) (by omega), hmult x]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.AdM
