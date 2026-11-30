-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.univFrame_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:09.42466+00:00
-- url     : https://prove2.me/submissions/7de79f28-70a2-48d0-9918-6dd45f254ba7

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_59.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_split
import Theorems.hex_97.hex_e6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF__V_inj_e7ee51ac71b5
import Theorems.hex_aa.hex_dd.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_codim_up
import Theorems.hex_e0.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_dim_down
import Theorems.hex_96.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_dv_change
import Theorems.hex_18.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_frame_change
import Theorems.hex_d8.hex_be.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_hor_exists
import Theorems.hex_d6.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_finrank_iSup_le
import Theorems.hex_a0.hex_8e.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_codim_iInf_le
import Theorems.hex_56.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_finrank_comap_eq
import Theorems.hex_7d.hex_7e.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_filS_le
import Theorems.hex_cb.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_finrank_filS
import Theorems.hex_c7.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_mult_le_lowCount
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_b6.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frame_exists
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f6.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_alg_5fb34176e3b5
import Theorems.hex_e0.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8
import Theorems.hex_57.hex_fd.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e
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
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    [Fintype (K →ₐ[Qp] LL)] (hArc : ArcCore W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hDR : Formalism.MainNotions.TruncatedSeriesCountingBounds.DdREqDcris PD LL) :
    Formalism.MainNotions.UnusedSlot80.UnivC.UnivFrameCore PD W := by
  intro A m T₂ c hsit
  obtain ⟨hCA, h5, hA, hT, hlow, hc⟩ := hsit
  have hjL : A.j ≤ A.len c := hA.2.2.2.1 c hc
  have hcrys : IsCrys PD T₂.ρ := hT.1
  obtain ⟨d, b₀, hb₀⟩ := Relay2.frame_exists W T₂ (c - ((A.len c : ℕ) : ZMod n))
    (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hCA T₂ hcrys).2
  obtain ⟨sol₀, hsol₀⟩ := hor_exists W hH hCA T₂ hcrys _ b₀ hb₀
  have hAC := ((hArc hCA h5 A hA c hc (A.len c) hjL le_rfl).2 T₂ hT).2.2.2 d b₀ sol₀ hsol₀
  obtain ⟨hLI, hSp⟩ := hAC.1
  have hcc : c - ((A.len c : ℕ) : ZMod n) + ((A.len c : ℕ) : ZMod n) = c := sub_add_cancel _ _
  rw [hcc] at hSp

  let β : Fin d → T₂.V ⊗[Qp] B := fun k => dv W T₂ (A.len c) b₀ (Pi.single k 1)
  let Φ : (Fin d → LL) →ₗ[LL] T₂.V ⊗[Qp] B := Fintype.linearCombination LL β
  have hβ : ∀ k, β k = ((φVB PD (LL := LL) (V := T₂.V)) ^ A.len c) (cmpD W T₂ (b₀ k)) := by
    intro k
    show dv W T₂ (A.len c) b₀ (Pi.single k 1) = _
    unfold dv
    rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same, one_smul]
  have hdvΦ : ∀ c₀, dv W T₂ (A.len c) b₀ c₀ = Φ c₀ := by
    intro c₀
    show _ = ∑ k, c₀ k • β k
    unfold dv
    exact Finset.sum_congr rfl fun k _ => by rw [hβ k]
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    have h0 : Φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have := Fintype.linearIndependent_iff.1 hLI (x - y) h0
    funext k
    have := this k
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hΦrange : DcrisL PD T₂.ρ (W.emb c) ≤ LinearMap.range Φ := by
    intro y hy
    rw [← hSp] at hy
    obtain ⟨f, hf⟩ := Submodule.mem_span_range_iff_exists_fun LL |>.1 hy
    exact ⟨f, hf⟩

  let upS : Finset ℕ := (Finset.range (A.len c)).filter fun s =>
    (A.ty (c - (s : ZMod n))).isUp = true
  let downS : Finset ℕ := (Finset.range (A.len c)).filter fun s =>
    (A.ty (c - (s : ZMod n))).isDown = true
  let U' : Submodule LL (Fin d → LL) :=
    ⨅ s ∈ upS, (FilS W T₂ c s ((A.ty (c - (s : ZMod n))).size)).comap Φ
  let V' : Submodule LL (Fin d → LL) := ⨆ s ∈ downS, (FilS W T₂ c s (-(A.η : ℤ))).comap Φ
  obtain ⟨d', g, R, hcount, hout, hVR⟩ := split (O := O) LL d U' V'
  let b' : Fin d' → W.DD T₂ := fun k => ∑ j, g k j • b₀ j
  have hb' : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T₂ (c - ((A.len c : ℕ) : ZMod n)) b' :=
    frame_change W T₂ _ b₀ hb₀ g
  obtain ⟨sol', hsol'⟩ := hor_exists W hH hCA T₂ hcrys _ b' hb'
  have hdv' : ∀ k, dv W T₂ (A.len c) b' (Pi.single k 1) = Φ (toLL LL d (g k)) := by
    intro k
    rw [dv_change W T₂ (A.len c) b₀ (fun j => (hb₀.1 j).1.1) g k, hdvΦ]
    rfl

  have hdV : d ≤ finrank LL T₂.V := by
    have hτ := (hDR hCA.1 T₂.V T₂.ρ T₂.cont hcrys).2 (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 c)
    have : FiniteDimensional LL ↥(DdRE PD T₂.ρ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 c)) := hτ.1
    have hli2 : LinearIndependent LL (fun k => ιV PD (LL := LL) (V := T₂.V) (β k)) :=
      hLI.map' (ιV PD (LL := LL) (V := T₂.V)) (LinearMap.ker_eq_bot.2 (ιV_inj PD))
    have hle : span LL (Set.range fun k => ιV PD (LL := LL) (V := T₂.V) (β k)) ≤
        DdRE PD T₂.ρ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine Formalism.MainNotions.UnusedSlot80.UnivC.ι_DdRE T₂.ρ (W.emb c) _ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver_alg W hCA.1 c)
        hCA.1.2 ?_
      rw [← hSp]
      exact Submodule.subset_span ⟨k, rfl⟩
    have h1 := (finrank_span_eq_card hli2).symm.le.trans (Submodule.finrank_mono hle)
    rw [Fintype.card_fin] at h1
    exact h1.trans hτ.2.1.le

  have hlev : ∀ s, ∀ τ₀ : K₀ →ₐ[Qp] LL, τ₀ = W.emb (c - (s : ZMod n)) →
      ∀ a, FildR PD T₂.ρ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 (c - (s : ZMod n))) a =
        (FilCris PD T₂.ρ a ⊓ DcrisL PD T₂.ρ τ₀).map (ιV PD (LL := LL) (V := T₂.V)) := by
    intro s τ₀ hτ₀ a
    have := ((hDR hCA.1 T₂.V T₂.ρ T₂.cont hcrys).2
      (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 (c - (s : ZMod n)))).2.2 a
    rw [this, Formalism.MainNotions.UnusedSlot80.UnivC.τOver_over W hCA.1 (c - (s : ZMod n)), hτ₀]

  have hup : ∀ s ∈ upS, d - finrank LL ↥((FilS W T₂ c s ((A.ty (c - (s : ZMod n))).size)).comap Φ) ≤ m := by
    intro s hs
    obtain ⟨hsr, hsu⟩ := Finset.mem_filter.1 hs
    obtain ⟨bs, hbs⟩ : ∃ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs := by
      revert hsu; cases A.ty (c - (s : ZMod n)) <;> simp [Formalism.MainNotions.LocalTheoryWindows.LT.isUp]
    have hok : A.η < bs := by have := hA.2.2.2.2.1 (c - (s : ZMod n)); rw [hbs] at this; exact this
    have hJ := hT.2 (c - (s : ZMod n)) _ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver_over W hCA.1 (c - (s : ZMod n)))
    rw [hbs] at hJ
    have hdim := ((hDR hCA.1 T₂.V T₂.ρ T₂.cont hcrys).2 (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hCA.1 (c - (s : ZMod n)))).2.1
    have hcu := codim_up PD T₂.ρ _ (W.emb (c - (s : ZMod n))) hdim (hlev s _ rfl) A.η bs A.S hok hJ
    have hml := mult_le_lowCount W hDR hCA.1 T₂ hcrys (c - (s : ZMod n)) A.η
    have hlw := hlow (c - (s : ZMod n)) (by rw [hbs]; rfl)
    have hX : finrank LL ↥((FilS W T₂ c s ((A.ty (c - (s : ZMod n))).size)).comap Φ) =
        finrank LL ↥(FilCris PD T₂.ρ (bs : ℤ) ⊓ DcrisL PD T₂.ρ (W.emb (c - (s : ZMod n)))) := by
      rw [finrank_comap_eq Φ hΦinj _ ((filS_le W T₂ c s _).trans hΦrange), finrank_filS, hbs]
      rfl
    rw [hX]
    omega

  have hdown : ∀ s ∈ downS, finrank LL ↥((FilS W T₂ c s (-(A.η : ℤ))).comap Φ) ≤ m := by
    intro s hs
    obtain ⟨hsr, hsu⟩ := Finset.mem_filter.1 hs
    obtain ⟨bs, hbs⟩ : ∃ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.down bs := by
      revert hsu; cases A.ty (c - (s : ZMod n)) <;> simp [Formalism.MainNotions.LocalTheoryWindows.LT.isDown]
    have hok : A.η < bs := by have := hA.2.2.2.2.1 (c - (s : ZMod n)); rw [hbs] at this; exact this
    have hJ := hT.2 (c - (s : ZMod n)) _ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver_over W hCA.1 (c - (s : ZMod n)))
    rw [hbs] at hJ
    have hcd := dim_down PD T₂.ρ _ (W.emb (c - (s : ZMod n))) (hlev s _ rfl) A.η bs A.S hok hJ
    have hml := mult_le_lowCount W hDR hCA.1 T₂ hcrys (c - (s : ZMod n)) A.η
    have hlw := hlow (c - (s : ZMod n)) (by rw [hbs]; rfl)
    have hX : finrank LL ↥((FilS W T₂ c s (-(A.η : ℤ))).comap Φ) =
        finrank LL ↥(FilCris PD T₂.ρ (-(A.η : ℤ)) ⊓ DcrisL PD T₂.ρ (W.emb (c - (s : ZMod n)))) := by
      rw [finrank_comap_eq Φ hΦinj _ ((filS_le W T₂ c s _).trans hΦrange), finrank_filS]
    rw [hX]
    omega
  have hro : upS.card + downS.card = Formalism.MainNotions.LocalTheoryWindows.ro A.ty A.len c := by
    unfold Formalism.MainNotions.LocalTheoryWindows.ro Formalism.MainNotions.LocalTheoryWindows.thickLv
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext s
      simp only [upS, downS, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨h1, ?_⟩; revert h2; cases A.ty (c - (s : ZMod n)) <;> simp [Formalism.MainNotions.LocalTheoryWindows.LT.isUp, Formalism.MainNotions.LocalTheoryWindows.LT.thick]
        · refine ⟨h1, ?_⟩; revert h2; cases A.ty (c - (s : ZMod n)) <;> simp [Formalism.MainNotions.LocalTheoryWindows.LT.isDown, Formalism.MainNotions.LocalTheoryWindows.LT.thick]
      · rintro ⟨h1, h2⟩
        revert h2; cases A.ty (c - (s : ZMod n)) <;> simp [Formalism.MainNotions.LocalTheoryWindows.LT.isUp, Formalism.MainNotions.LocalTheoryWindows.LT.isDown, Formalism.MainNotions.LocalTheoryWindows.LT.thick, h1]
    · rw [Finset.disjoint_filter]
      intro s _ h1 h2
      revert h1 h2; cases A.ty (c - (s : ZMod n)) <;> simp [Formalism.MainNotions.LocalTheoryWindows.LT.isUp, Formalism.MainNotions.LocalTheoryWindows.LT.isDown]
  refine ⟨d', b', sol', R, hsol', ?_, ?_, ?_⟩
  ·
    have hU := codim_iInf_le upS fun s => (FilS W T₂ c s ((A.ty (c - (s : ZMod n))).size)).comap Φ
    have hV := finrank_iSup_le downS fun s => (FilS W T₂ c s (-(A.η : ℤ))).comap Φ
    rw [Module.finrank_fin_fun] at hU
    have hU2 : ∑ s ∈ upS, (d - finrank LL ↥((FilS W T₂ c s ((A.ty (c - (s : ZMod n))).size)).comap Φ))
        ≤ upS.card * m := by
      simpa using Finset.sum_le_card_nsmul upS _ m hup
    have hV2 : ∑ s ∈ downS, finrank LL ↥((FilS W T₂ c s (-(A.η : ℤ))).comap Φ) ≤ downS.card * m := by
      simpa using Finset.sum_le_card_nsmul downS _ m hdown
    have : R.card ≤ (upS.card + downS.card) * m := by
      have := hcount
      simp only [U', V'] at this
      nlinarith
    rw [← hro]
    linarith
  ·
    intro k hk s hs bs hty
    have hsU : s ∈ upS := Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, by rw [hty]; rfl⟩
    have h1 : toLL LL d (g k) ∈ U' := hout k hk
    have h2 : toLL LL d (g k) ∈ (FilS W T₂ c s ((A.ty (c - (s : ZMod n))).size)).comap Φ :=
      (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h1 s) hsU
    rw [hty] at h2
    rw [hdv' k]
    exact h2
  ·
    intro s hs bs hty x hx
    have hsD : s ∈ downS := Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, by rw [hty]; rfl⟩
    obtain ⟨y, rfl⟩ := hΦrange (filS_le W T₂ c s _ hx)
    have hyV : y ∈ V' := (le_iSup₂ (f := fun s (_ : s ∈ downS) =>
      (FilS W T₂ c s (-(A.η : ℤ))).comap Φ) s hsD) hx
    have hy := hVR hyV
    have hm := Submodule.mem_map_of_mem (f := Φ) hy
    rw [Submodule.map_span, Set.image_image] at hm
    have hfun : (fun k => dv W T₂ (A.len c) b' (Pi.single k 1)) = fun k => Φ (toLL LL d (g k)) :=
      funext hdv'
    rw [hfun]
    exact hm
end Formalism.MainNotions.UnusedSlot80.UnivF
