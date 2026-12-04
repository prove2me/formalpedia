-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.arc_section_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:00:16.961762+00:00
-- url     : https://prove2.me/submissions/d7dc532b-9fd8-4ead-af4f-c748ba88eb48

import Mathlib
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulPowDifferenceIdentity
import Theorems.hex_28.hex_9a.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_sub
import Theorems.hex_e3.hex_c0.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_add
import Theorems.hex_8f.hex_1c.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_smul_invariant
import Theorems.hex_a4.hex_b0.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_smul_scalar
import Theorems.hex_6c.hex_8b.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_sum
import Theorems.hex_8d.hex_45.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_map
import Theorems.hex_28.hex_c1.Thm_Formalism_MainNotions_N_Ln17_inPi0Lattice_series_trunc
import Theorems.hex_f5.hex_c4.Thm_Formalism_MainNotions_N_Ln17_frameVector_single
import Theorems.hex_c6.hex_dd.Thm_Formalism_MainNotions_N_Ln17_exists_l_pow_integral
import Theorems.hex_43.hex_d8.Thm_Formalism_MainNotions_N_Ln17_inFP_frobenius_pow
import Theorems.hex_21.hex_be.Thm_Formalism_MainNotions_N_Ln17_inFP_of_mul_unit
import Theorems.hex_35.hex_9d.Thm_Formalism_MainNotions_N_Ln17_smul_pow_difference_identity
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_02.hex_33.Thm_Formalism_MainNotions_LiftingTheory_invariants_eq_constants_add_uniformizer
import Theorems.hex_ae.hex_b5.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_constantCoeff_zero
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d1.hex_03.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulO
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_c8.hex_7d.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_sum_letter
import Theorems.hex_c9.hex_50.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_M_pos
import Theorems.hex_b1.hex_2b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_arith_M
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_ab.hex_ab.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_lA_pow_smul
import Theorems.hex_42.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_map
import Theorems.hex_76.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_smul
import Theorems.hex_8a.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sum
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_ef.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lsmul_eq
import Theorems.hex_0d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mapA_smul
import Theorems.hex_ab.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_cong
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_e5.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_crisMap__VB_pow_beb0fd5d5020
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_5a.hex_60.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_lsmul_e56052db91e0
import Theorems.hex_7e.hex_f9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_map_6412686cd07c
import Theorems.hex_88.hex_14.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_osmul_9c52eff98009
import Theorems.hex_06.hex_e6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_smul_a2c92e7149f4
import Theorems.hex_43.hex_3f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sub_7d8f4ee5fff6
import Theorems.hex_19.hex_a5.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sum_947ea933fea1
import Theorems.hex_b5.hex_56.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_zero_9fd084a92673
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
import Theorems.hex_1f.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_map__pow_c5b715685b4b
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module Formalism.MainNotions.UnusedSlot80
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hArc : 5 ≤ PD.p → ArcCore W) :
    Formalism.MainNotions.N.FrobeniusPowerSeries.ArcSecMapCore W := by
  intro hCA hp5 A hA c hc e hje hel T₁ T₂ F hW₁ hW₂ d₁ b₁ sol₁ hb₁ d b sol hb
  set c' : ZMod n := c - ((A.len c : ℕ) : ZMod n) with hc'
  have h9 : Formalism.MainNotions.LiftingTheory.P9π₀ W := (Formalism.MainNotions.LiftingTheory.uniformizer_ring_and_module_clauses W hP9 hCA T₂ hW₂.1).1
  have hπ : W.π₀ ∈ W.AΔ := h9.1
  have hC := Relay2.ctx_of W hinj hO2 hP9 hH hTr hCA T₂ hW₂.1
  refine ⟨fun x hx => Relay2.inMultiple_map W F hW₁.1 hW₂.1 c' e 1 hx, ?_⟩

  have hFb : ∀ m, Formalism.MainNotions.LiftingTheory.InNΔi W T₂ c' (W.map F (b₁ m)) :=
    fun m => Relay2.InNΔi_map W F hW₁.1 hW₂.1 c' (hb₁.1.1 m)
  choose β hβ using fun m => (hb.1.2 _ (hFb m)).exists
  let μ : Fin d₁ → Fin d → O := fun m k => PowerSeries.constantCoeff (β m k c')
  have hbN : ∀ k, b k ∈ W.N T₂ := fun k => (hb.1.1 k).1.1
  have hbl : ∀ k, (letE c' : LetA O n) • b k = b k := fun k => Relay2.InNΔi_letter W T₂ c' (hb.1.1 k)

  have hii : ∀ m, Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B F.f (dv W T₁ e b₁ (Pi.single m 1)) = dvO W T₂ e b (μ m) := by
    intro m
    have hb1N : b₁ m ∈ W.N T₁ := (hb₁.1.1 m).1.1
    have hx : W.map F (b₁ m) ∈ W.N T₂ := (hFb m).1.1
    have hsumN : ∑ k, β m k • b k ∈ W.N T₂ := (hβ m).2 ▸ hx
    have e1 : dv W T₁ e b₁ (Pi.single m 1) =
        ((φVB PD (LL := LL) (V := T₁.V)) ^ e) (cmpD W T₁ (b₁ m)) := by
      unfold dv
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rw [e1, ArcC.crisMap_φVB_pow, ArcF.cmpD_of_mem W T₁ hb1N]
    have h1 : Formalism.MainNotions.TruncatedSeriesCountingBounds.crisMap B F.f (W.cmp T₁ ⟨b₁ m, hb1N⟩) = W.cmp T₂ ⟨W.map F (b₁ m), hx⟩ :=
      (W.cmp_map F hW₁.1 hW₂.1 ⟨b₁ m, hb1N⟩ hx).symm
    have h2 : (⟨W.map F (b₁ m), hx⟩ : ↥(W.N T₂)) = ⟨∑ k, β m k • b k, hsumN⟩ := Subtype.ext (hβ m).2
    rw [h1, h2, ArcF.cmp_sum_letter W T₂ c' b hbN hbl (β m) hsumN, map_sum]
    unfold dvO dv
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ArcF.cmpD_of_mem W T₂ (hbN k)]
  refine ⟨μ, hii, ?_⟩

  intro x g hx hg hrep
  obtain ⟨κ, κ', Hh₁, a₁, hHh₁, ha₁, hX⟩ := hrep
  have hM1 : 1 ≤ A.M PD.p := Relay2.M_pos A PD.p
  have hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p := Relay2.arith_M PD.p A.G₀ A.h PD.hp.two_le hA.2.2.2.2.2.1

  obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ (k : Fin d) (r : Fin (A.M PD.p)) (j : Fin d),
      0 ≤ v ((PD.p : LL) ^ (κ + t) * sol k r j) := by
    choose tf htf using fun (q : Fin d × Fin (A.M PD.p) × Fin d) =>
      exists_l_pow_integral (v := v) (PD := PD) W.v_l (sol q.1 q.2.1 q.2.2)
    refine ⟨∑ q, tf q, fun k r j => htf (k, r, j) _ ?_⟩
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (k, r, j)))
      (Nat.le_add_left _ _)
  choose y₂ hy₂ using fun (k : Fin d) (r : Fin (A.M PD.p)) (j : Fin d) => hO2 _ (ht k r j)
  let Y : Fin d → ℕ → Fin d → O := fun k r j => if h : r < A.M PD.p then y₂ k ⟨r, h⟩ j else 0
  have hY : ∀ k, ∀ r < A.M PD.p, ∀ j, algebraMap O LL (Y k r j) = (PD.p : LL) ^ (κ + t) * sol k r j := by
    intro k r hr j
    simp only [Y, dif_pos hr]
    exact hy₂ k ⟨r, hr⟩ j
  let Hh : Fin d → W.DD T₂ := fun k =>
    ∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T₂ b (Y k r)
  have hHh : ∀ k, IsHorTr W T₂ b sol (A.M PD.p) (κ + t) k (Hh k) := fun k => ⟨Y k, hY k, rfl⟩

  let E : Fin d₁ → W.DD T₂ := fun m => lA W ^ t • W.map F (Hh₁ m) - ∑ k, μ m k • Hh k
  have hEsol : ∀ m, Relay2.SolOK W T₂ c' (A.M PD.p) 0 0 (E m) := by
    intro m
    obtain ⟨y₁, hy₁, hH₁⟩ := hHh₁ m

    have hy₁0 : ∀ j, algebraMap O LL (y₁ 0 j) = (PD.p : LL) ^ κ * (Pi.single m (1 : LL) : Fin d₁ → LL) j := by
      intro j; rw [hy₁ 0 hM1 j, (hb₁.2 m).2]
    have hv₁ := frameVector_single W T₁ hinj b₁ m κ (y₁ 0) hy₁0
    have hD1 : InPi0Lattice W T₁ c' (Hh₁ m - (((PD.p : ℕ) : O) ^ κ) • b₁ m) := by
      rw [hH₁, ← hv₁]; exact inPi0Lattice_series_trunc W T₁ c' hπ b₁ hb₁.1.1 y₁ _ hM1
    have hD2 : ∀ k, InPi0Lattice W T₂ c' (Hh k - (((PD.p : ℕ) : O) ^ (κ + t)) • b k) := by
      intro k
      have hyk0 : ∀ j, algebraMap O LL (Y k 0 j) = (PD.p : LL) ^ (κ + t) * (Pi.single k (1 : LL) : Fin d → LL) j := by
        intro j; rw [hY k 0 hM1 j, (hb.2 k).2]
      rw [← frameVector_single W T₂ hinj b k (κ + t) (Y k 0) hyk0]
      exact inPi0Lattice_series_trunc W T₂ c' hπ b hb.1.1 (Y k) _ hM1
    have hD3 : InPi0Lattice W T₂ c' (W.map F (b₁ m) - ∑ k, μ m k • b k) := by
      rw [(hβ m).2, ← Finset.sum_sub_distrib]
      refine inPi0Lattice_sum W T₂ c' _ _ fun k _ => ?_
      obtain ⟨a₀, tt, htt, hsplit⟩ := Formalism.MainNotions.LiftingTheory.invariants_eq_constants_add_uniformizer W h9 (β m k) ((hβ m).1 k).1
      have hμ : μ m k = a₀ c' := by
        show PowerSeries.constantCoeff (β m k c') = a₀ c'
        rw [hsplit, Pi.add_apply, Pi.mul_apply, map_add, map_mul, Formalism.MainNotions.LiftingTheory.uniformizer_constantCoeff_zero W h9 c', zero_mul,
          add_zero, PowerSeries.constantCoeff_C]
      have hCl : ((fun j => PowerSeries.C (a₀ j)) : LetA O n) * letE c' =
          algebraMap O (LetA O n) (a₀ c') * letE c' := by
        funext j
        by_cases h : j = c'
        · subst h; simp [letE]
        · simp [letE, h]
      refine ⟨tt • b k, Relay2.InNΔi_smul W T₂ c' htt (hb.1.1 k), ?_⟩
      have e1 : ((fun j => PowerSeries.C (a₀ j)) : LetA O n) • b k = a₀ c' • b k := by
        conv_lhs => rw [← hbl k]
        rw [smul_smul, hCl, ← smul_smul, hbl k, algebraMap_smul]
      rw [hsplit, add_smul, e1, hμ, mul_smul]
      abel
    refine ⟨?_, ?_⟩
    · have key : E m = lA W ^ t • (W.map F (Hh₁ m) - (((PD.p : ℕ) : O) ^ κ) • W.map F (b₁ m)) -
          ∑ k, μ m k • (Hh k - (((PD.p : ℕ) : O) ^ (κ + t)) • b k) +
          (((PD.p : ℕ) : O) ^ (κ + t)) • (W.map F (b₁ m) - ∑ k, μ m k • b k) := by
        simp only [E]
        rw [← Relay2.lsmul_eq, ← Relay2.lsmul_eq]
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, ← pow_add]
        rw [show t + κ = κ + t by omega]
        simp only [mul_comm (μ m _)]
        abel
      rw [key]
      refine inPi0Lattice_add W T₂ c' (inPi0Lattice_sub W T₂ c' ?_ ?_) ?_
      · exact inPi0Lattice_smul_invariant W T₂ c' (W.AΔ.pow_mem (Relay2.lA_mem W) t)
          (by have h := inPi0Lattice_map W F hW₁.1 hW₂.1 c' hD1; rwa [map_sub, ArcC.map_smulO] at h)
      · exact inPi0Lattice_sum W T₂ c' _ _ fun k _ => inPi0Lattice_smul_scalar W T₂ c' _ (hD2 k)
      · exact inPi0Lattice_smul_scalar W T₂ c' _ hD3
    · obtain ⟨x₁, hx₁, ex₁⟩ := (hb₁.2 m).1 (A.M PD.p) κ y₁ hy₁
      choose x₂ hx₂ ex₂ using fun k => (hb.2 k).1 (A.M PD.p) (κ + t) (Y k) (hY k)
      rw [← hH₁, smul_zero, sub_zero] at ex₁
      have ex₂' : ∀ k, W.γ T₂ (Hh k) - Hh k = W.π₀ ^ A.M PD.p • x₂ k := by
        intro k; have := ex₂ k; rw [smul_zero, sub_zero] at this; exact this
      refine ⟨lA W ^ t • W.map F x₁ - ∑ k, μ m k • x₂ k,
        Relay2.InNΔi_sub W T₂ c' (Relay2.InNΔi_lsmul W T₂ c' t (Relay2.InNΔi_map W F hW₁.1 hW₂.1 c' hx₁))
          (Relay2.InNΔi_sum W T₂ c' _ _ fun k _ => Relay2.InNΔi_osmul W T₂ c' _ (hx₂ k)), ?_⟩
      have hγF : W.γ T₂ (W.map F (Hh₁ m)) = W.map F (W.γ T₁ (Hh₁ m)) := (W.map_γ F W.gam _).symm
      have eγ₁ : W.γ T₁ (Hh₁ m) = Hh₁ m + W.π₀ ^ A.M PD.p • x₁ := by rw [← ex₁]; abel
      have eγ₂ : ∀ k, W.γ T₂ (Hh k) = Hh k + W.π₀ ^ A.M PD.p • x₂ k := fun k => by rw [← ex₂' k]; abel
      simp only [E, smul_zero, sub_zero, map_sub, Relay2.γ_lsmul, map_sum, map_smul, hγF, eγ₁, eγ₂,
        map_add, Relay2.mapA_smul, smul_add, Finset.sum_add_distrib, smul_sub, Finset.smul_sum]
      have hc1 : lA W ^ t • W.π₀ ^ A.M PD.p • W.map F x₁ = W.π₀ ^ A.M PD.p • lA W ^ t • W.map F x₁ :=
        smul_comm _ _ _
      have hc2 : ∀ k, μ m k • W.π₀ ^ A.M PD.p • x₂ k = W.π₀ ^ A.M PD.p • μ m k • x₂ k :=
        fun k => smul_comm _ _ _
      rw [hc1, Finset.sum_congr rfl fun k _ => hc2 k]
      abel

  have hzero : Relay2.SolOK W T₂ c' (A.M PD.p) 0 0 0 :=
    ⟨⟨0, Relay2.InNΔi_zero W T₂ c', (smul_zero _).symm⟩, 0, Relay2.InNΔi_zero W T₂ c', by simp⟩
  choose K hK using fun m => Relay2.solOK_cong W T₂ hC c' A.j (2 * A.G₀) (A.M PD.p) hM (hEsol m) hzero
  obtain ⟨u, hu, hφJJ⟩ := (hArc hp5 hCA hp5 A hA c hc e hje hel).1
  have hEP : ∀ m, InFP W T₂ c' e (W.π₀ * abelian₂ W A (c' + (e : ZMod n)) e ^ 2)
      (lA W ^ K m • ((W.φD T₂) ^ e) (E m)) := by
    intro m
    have h1 := inFP_frobenius_pow W T₂ c' A.j (e - A.j) _ (hK m)
    rw [Nat.sub_add_cancel hje, hφJJ, map_zero, sub_zero, Relay2.φpow_lsmul, ← Module.End.mul_apply,
      ← pow_add, Nat.sub_add_cancel hje] at h1
    exact inFP_of_mul_unit W T₂ c' e _ u hu h1
  have hXF := Relay2.inMultiple_map W F hW₁.1 hW₂.1 c' e _ hX
  simp only [Relay2.mapA_smul, map_sub, map_sum, Relay2.map_φpow] at hXF
  have hA : ∑ m, a₁ m • ((W.φD T₂) ^ e) (E m) =
      lA W ^ t • ∑ m, a₁ m • ((W.φD T₂) ^ e) (W.map F (Hh₁ m)) -
        ∑ k, (∑ m, a₁ m * algebraMap O (LetA O n) (μ m k)) • ((W.φD T₂) ^ e) (Hh k) := by
    have h1 : ∀ m, a₁ m • ((W.φD T₂) ^ e) (E m) =
        lA W ^ t • (a₁ m • ((W.φD T₂) ^ e) (W.map F (Hh₁ m))) -
          ∑ k, (a₁ m * algebraMap O (LetA O n) (μ m k)) • ((W.φD T₂) ^ e) (Hh k) := by
      intro m
      simp only [E, map_sub, Relay2.φpow_lsmul, map_sum, map_smul, smul_sub, Finset.smul_sum]
      congr 1
      · exact smul_comm _ _ _
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← algebraMap_smul (LetA O n) (μ m k), smul_smul]
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
  refine ⟨κ + t, κ' + ∑ m, K m, Hh, fun k => ∑ m, a₁ m * algebraMap O (LetA O n) (μ m k), hHh,
    fun k => ⟨?_, ?_⟩, ?_⟩
  · exact W.AΔ.sum_mem fun m _ => W.AΔ.mul_mem (ha₁ m).1 (W.AΔ.algebraMap_mem _)
  · rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, (ha₁ m).2, map_mul, ← IsScalarTower.algebraMap_apply O (LetA O n) W.EE]
  · have hS : ∀ m, InFP W T₂ c' e (W.π₀ * abelian₂ W A (c' + (e : ZMod n)) e ^ 2)
        (a₁ m • (lA W ^ (∑ m, K m) • ((W.φD T₂) ^ e) (E m))) := by
      intro m
      have hle : K m ≤ ∑ m, K m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      rw [show ∑ m, K m = (∑ m, K m - K m) + K m by omega, pow_add, mul_smul]
      exact Relay2.inMultiple_smul W T₂ c' e _ (ha₁ m).1 (Relay2.inMultiple_lA_pow_smul W T₂ c' e _ _ (hEP m))
    have h2 := Relay2.inMultiple_add W T₂ c' e _ (Relay2.inMultiple_lA_pow_smul W T₂ c' e _ ((∑ m, K m) + t) hXF)
      (Relay2.inMultiple_lA_pow_smul W T₂ c' e _ κ' (Relay2.inMultiple_sum W T₂ c' e _ Finset.univ _ fun m _ => hS m))
    convert h2 using 1
    have hB : ∑ m, a₁ m • (lA W ^ (∑ m, K m) • ((W.φD T₂) ^ e) (E m)) =
        lA W ^ (∑ m, K m) • ∑ m, a₁ m • ((W.φD T₂) ^ e) (E m) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    rw [hB, hA]
    exact smul_pow_difference_identity (lA W) _ _ _ _ κ' (∑ m, K m) κ t
end Formalism.MainNotions.N.Ln17
