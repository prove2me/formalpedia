-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lemGA_la_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:55.865629+00:00
-- url     : https://prove2.me/submissions/f3ea55f1-e104-4cca-aa84-a013612bc61c

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_50.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_PullbackLevelTwoToOne
import Theorems.hex_b3.hex_4a.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_dl_smul
import Theorems.hex_d8.hex_b3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_dl_trunc
import Theorems.hex_7b.hex_90.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_pullback_level_two_to_one
import Theorems.hex_c5.hex_91.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_pull1N
import Theorems.hex_b5.hex_c2.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_q_pow_smul_frobenius_mem__1750902ffad5
import Theorems.hex_7e.hex_d8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_parity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d0.hex_d7.Thm_Formalism_MainNotions_LiftingTheory_lifta_qpow_bij
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_11.hex_50.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____cancel_60db67ff708a
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hT2 : Formalism.MainNotions.CrystallineLiftingInputs.TTool2 W)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W)
    (hJ : ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
      SetCS W d T₁ T₂ F b S η m → Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T₂ (MiW d b S η) (hiW d b S η)) :
    LemGA_la W := by
  intro d T₁ T₂ F b S η m hset i hi y hyN hyD
  have hsetc := hset
  obtain ⟨hA, hp11, hn, ⟨hdom, -, -⟩, ⟨ζ, hζ⟩, hsur, -, -, hbig, -⟩ := hset
  haveI := hdom
  have hs : W.s = 1 := hA.2.1
  have hc2 : IsCrys PD T₂.ρ := hsur.2.1
  have hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0 := by
    intro c hc
    haveI : NeZero PD.p := ⟨by omega⟩
    have hpL : ((PD.p : ℕ) : LL) ≠ 0 := hζ.neZero'.out
    have hpO : ((PD.p : ℕ) : O) ≠ 0 := fun h =>
      hpL (by rw [← map_natCast (algebraMap O LL), h, map_zero])
    exact (mul_eq_zero.1 hc).resolve_left hpO
  have hfin : finrank K₀ K = 1 := by
    have e := LinearEquiv.ofBijective (Algebra.linearMap K₀ K) hA.1
    rw [← e.finrank_eq, finrank_self]
  obtain ⟨-, -, h9f⟩ := h9 T₂ hc2 hs hA.2.2
  obtain ⟨-, hmod⟩ := h9f hfin
  obtain ⟨-, hγN⟩ := hmod
  have hyΔ : y ∈ W.NΔ T₂ := ⟨hyN, hyD.2⟩
  obtain ⟨y', hy'Δ, hy'⟩ := hγN y hyΔ
  have hInI : Formalism.MainNotions.CrystallineLiftingInputs.InI W T₂ (i - 2) y := by
    refine ⟨hyD, ⟨0, ?_⟩, ⟨y', hy'Δ.1, hy'Δ.2, by rw [pow_one]; exact hy'⟩⟩
    first
      | exact hyN
      | (simp only [LocWach.InvN]; simpa using hyN)
      | (unfold LocWach.InvN; simpa [Formalism.MainNotions.DeltaInvariantLattices.invN, Formalism.MainNotions.DeltaInvariantLattices.smulA] using hyN)
  have hqΔ : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := W.AΔ.add_mem hR.πΔ (Subalgebra.natCast_mem _ _)
  set H := hpar n b S + η with hH
  obtain ⟨hex, hcl, -⟩ := (hT2 hA hp11 2 1 (2 * H) (lemG_sig PD.p H) (Or.inr ⟨rfl, rfl, rfl⟩)).1
    T₂ hc2 (i - 2)
  obtain ⟨la, hla⟩ := hex y hInI
  obtain ⟨hdiff, p0, hp0, hγla⟩ := hcl y la hInI hla
  have h5T := h5 T₂ _ _ hc2 (hJ d T₁ T₂ F b S η m hsetc)
  have hpar1 : ((i - 1).val + d) % 2 = 0 := lemGAla_parity hn d i hi
  have hM1 : MiW d b S η (i - 1) = b (i - 1) + S := by simp [MiW, hpar1]
  have hMi : MiW d b S η i = η := by simp [MiW, hi]
  have hgen1 : ∀ x, x ∈ W.N T₂ → Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ (i - 2) x →
      Formalism.MainNotions.LiftingTheory.qp W ^ (b (i - 1) + S) • W.φD T₂ x ∈ W.N T₂ := by
    intro x hx hxD
    have h := q_pow_smul_frobenius_mem' W T₂ hR hs h5T (i - 2) x hx hxD
    rwa [show i - 2 + 1 = i - 1 by ring, hM1] at h
  have hgen2 : ∀ x, x ∈ W.N T₂ → Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ (i - 1) x →
      Formalism.MainNotions.LiftingTheory.qp W ^ η • W.φD T₂ x ∈ W.N T₂ := by
    intro x hx hxD
    have h := q_pow_smul_frobenius_mem' W T₂ hR hs h5T (i - 1) x hx hxD
    rwa [sub_add_cancel, hMi] at h
  have hla_mem : la ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T₂ (i - 2) 2 := by
    have hgenp : ((PD.p : ℕ) : O) ^ lemG_sig PD.p H • ((W.φD T₂) ^ 2) y ∈
        Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T₂ (i - 2) 2 := by
      rw [← algebraMap_smul (LetA O n)]
      refine Submodule.smul_mem _ _ ?_
      unfold Formalism.MainNotions.CrystallineLiftingInputs.pullJ
      exact Submodule.subset_span ⟨y, ⟨hyN, hyD⟩, rfl⟩
    have h := Submodule.add_mem _ hdiff hgenp
    rwa [sub_add_cancel] at h
  have hpull : Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) • la ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T₂ (i - 1) 1 := by
    have h := pullback_level_two_to_one W T₂ (i - 2) (b (i - 1) + S) hR.πΔ hgen1 la hla_mem
    rwa [show i - 2 + 1 = i - 1 by ring] at h
  have hDLi : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ i la := by
    have h := lemGAla_dl_trunc W T₂ hO hR.πΔ hyD hla
    simpa using h
  have hp0' : Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) • p0 ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T₂ (i - 1) 1 := by
    have h := pullback_level_two_to_one W T₂ (i - 2) (b (i - 1) + S) hR.πΔ hgen1 p0 hp0
    rwa [show i - 2 + 1 = i - 1 by ring] at h
  have hN1 := lemGAla_pull1N W T₂ (i - 1) η hgen2 _ hp0'

  have hle : ⌈aR PD.p H⌉₊ + b i + η ≤ 2 * H := by
    have hbi : b i ≤ hpar n b S :=
      le_trans (Finset.le_sup (f := b) (Finset.mem_univ i)) (Nat.le_add_right _ _)
    have hb := hbig i
    rcases le_or_gt 0 (aR PD.p H) with h0 | h0
    · have hc := Nat.ceil_lt_add_one h0
      have hbi' : (b i : ℝ) ≤ (hpar n b S : ℝ) := by exact_mod_cast hbi
      have hreal : ((⌈aR PD.p H⌉₊ : ℕ) : ℝ) + (b i : ℝ) + (η : ℝ) ≤ 2 * ((hpar n b S : ℝ) + η) := by
        linarith
      rw [hH]
      exact_mod_cast hreal
    · have hc : ⌈aR PD.p H⌉₊ = 0 := Nat.ceil_eq_zero.2 h0.le
      rw [hc, hH]
      omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  set a := W.π₀ * Formalism.MainNotions.LiftingTheory.qp W ^ (⌈aR PD.p H⌉₊ + b i) with ha_def
  have haΔ : a ∈ W.AΔ := W.AΔ.mul_mem hR.πΔ (W.AΔ.pow_mem hqΔ _)
  have hpkΔ : Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) ∈ W.AΔ :=
    W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ (W := W) hqΔ 1) _
  have hcancel : ∀ x x' : W.DD T₂, a • x = a • x' → x = x' := by
    intro x x' h
    rw [ha_def, mul_comm, ← smul_smul, ← smul_smul] at h
    have h1 := (Formalism.MainNotions.LiftingTheory.lifta_qpow_bij W hR T₂ _).1 h
    obtain ⟨u, hu⟩ := hR.πU
    exact Formalism.MainNotions.LiftingTheory.lifta_π₀_cancel W T₂ (↑u⁻¹ : W.EE) (by rw [← hu]; exact u.mul_inv) x x' h1
  set w := Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) • (W.γ T₂ la - la) with hw_def
  have hγDL : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ i (W.γ T₂ la) := by
    refine ⟨?_, fun δ hδ => ?_⟩
    · conv_lhs => rw [← Formalism.MainNotions.WachCoordinates.Br.γA_letE W W.gam i]
      rw [← Formalism.MainNotions.LiftingTheory.liftb_γ_smul, hDLi.1]
    · show W.γD T₂ δ (W.γD T₂ W.gam la) = W.γD T₂ W.gam la
      rw [← W.γD_mul, mul_comm, W.γD_mul, hDLi.2 δ hδ]
  have hwDL : Formalism.MainNotions.CrystallineLiftingInputs.DL W T₂ i w := by
    refine lemGAla_dl_smul W T₂ hpkΔ ⟨?_, fun δ hδ => ?_⟩
    · rw [smul_sub, hγDL.1, hDLi.1]
    · rw [map_sub, hγDL.2 δ hδ, hDLi.2 δ hδ]
  set z := Formalism.MainNotions.LiftingTheory.qp W ^ t • (Formalism.MainNotions.LiftingTheory.qp W ^ η • (Formalism.MainNotions.LiftingTheory.pk W 1 ^ (b (i - 1) + S) • p0))
    with hz_def
  have hzN : z ∈ W.N T₂ := Submodule.smul_mem _ _ hN1
  have hz_eq : a • z = w := by
    rw [hw_def, hγla, hz_def, ha_def, Formalism.MainNotions.CrystallineLiftingInputs.fMX, ht]
    simp only [smul_smul]
    congr 1
    ring
  refine ⟨la, hla, hDLi, hpull, z, hzN, ⟨hcancel _ _ ?_, fun δ hδ => hcancel _ _ ?_⟩, ?_⟩
  · rw [smul_smul, mul_comm, ← smul_smul, hz_eq, hwDL.1]
  · calc a • W.γD T₂ δ z = W.γA δ a • W.γD T₂ δ z := by rw [haΔ δ hδ]
      _ = W.γD T₂ δ (a • z) := (Formalism.MainNotions.LiftingTheory.wmap_γD_smul W T₂ δ a z).symm
      _ = a • z := by rw [hz_eq, hwDL.2 δ hδ]
  · rw [← hw_def, ← hz_eq]
end Formalism.MainNotions.RamifiedCoefficientChains.S9
