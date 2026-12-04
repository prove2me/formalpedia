-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.sec_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:07:33.832768+00:00
-- url     : https://prove2.me/submissions/6e84761d-edb3-4742-996a-759d0ebf9ece

import Definitions.hex_14.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IndepStep
import Definitions.hex_39.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrameInvPoly
import Theorems.hex_c4.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_LevC_indep
import Theorems.hex_d4.hex_57.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC_frame_inv_poly__53addb36f012
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_Pp_repr
import Theorems.hex_cd.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phi_trunc
import Theorems.hex_4e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_horTr_scale
import Theorems.hex_7e.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lA_mem
import Theorems.hex_e8.hex_30.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_unit
import Theorems.hex_74.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_iff
import Theorems.hex_e3.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_sub
import Theorems.hex_51.hex_37.Thm_Formalism_MainNotions_UnusedSlot80_LevC_rv_up
import Theorems.hex_3e.hex_53.Thm_Formalism_MainNotions_UnusedSlot80_LevC_yM_gen
import Theorems.hex_62.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Ex_mono
import Theorems.hex_83.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_int_of_bd
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_a0.hex_ff.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF_aeval_mem_A__a8d8613f7e9a
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL)) (hV : Formalism.MainNotions.WachCoordinates.Br.ValRing (LL := LL) O v)
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5p : 5 ≤ PD.p)
    (T : LocLat G Qp LL O) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts) (hT : Win W A T) {d : ℕ}
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (hb : IsHor W T c' b sol) (e : ℕ)
    (x : W.DD T) (f g : Fin d → W.EE)
    (hf : RepVV W T c' e (A.M PD.p) (abelian₂ W A (c' + (e : ZMod n)) e) b sol x f)
    (hg : RepVV W T c' e (A.M PD.p) (abelian₂ W A (c' + (e : ZMod n)) e) b sol x g)
    (hfr : ∀ k, InFr W (c' + (e : ZMod n)) 1 (abelian₂ W A (c' + (e : ZMod n)) e) (f k))
    (hgr : ∀ k, InFr W (c' + (e : ZMod n)) 1 (abelian₂ W A (c' + (e : ZMod n)) e) (g k)) :
    ∃ t : ℕ, ∀ k, InFr W (c' + (e : ZMod n)) (W.π₀ * abelian₂ W A (c' + (e : ZMod n)) e) 1
      (lE W t * (f k - g k)) := by
  have hl : 2 ≤ PD.p := PD.hp.two_le
  set a : ZMod n := c' + (e : ZMod n) with hadef
  set Λ : LetA O n := abelian₂ W A a e with hΛdef
  set M : ℕ := A.M PD.p with hMdef
  obtain ⟨U, hU⟩ := lam_unit W hR A a e
  have hΛc : ∀ y z : W.EE, algebraMap (LetA O n) W.EE Λ * y = algebraMap (LetA O n) W.EE Λ * z → y = z :=
    fun y z h => by
      have hU' : (U : W.EE) = algebraMap (LetA O n) W.EE Λ := hU
      rw [← hU'] at h
      have := congrArg (fun w => ((U⁻¹ : W.EEˣ) : W.EE) * w) h
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
  have h0 := repVV_sub W hinj T c' e M Λ b sol x x f g hf hg
  rw [sub_self, repVV_iff] at h0
  obtain ⟨κ, Hh, hHh, hRV⟩ := h0
  set K : ℕ := κ + Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p M with hKdef
  have hRV' := rv_up W T c' e Λ κ (Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p M) Hh 0 (f - g) hRV
  obtain ⟨κ', aa, haa, hP⟩ := hRV'
  choose yy hyy hHe using fun k => horTr_scale W T b sol M κ (Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p M) k (hHh k)

  choose uf huf hfu using hfr
  choose ug hug hgu using hgr
  have haa_eq : ∀ k, aa k = letE a * (uf k - ug k) := by
    intro k
    apply W.EE_inj
    rw [← (haa k).2, Pi.sub_apply, mul_sub, hfu k, hgu k, ← map_sub]
    congr 1; ring
  have haal : ∀ k, letE a * aa k = aa k := by
    intro k; rw [haa_eq k, ← mul_assoc, letE_mul_self]

  simp only [smul_zero, zero_sub, smul_neg] at hP
  obtain ⟨p, hp, hpe⟩ := hP
  obtain ⟨δ, hδ, hpδ⟩ := Formalism.MainNotions.UnusedSlot80.ArcF.Pp_repr W T c' e b hb.1 p hp
  set Y : LetA O n := (W.φA ^ e) W.π₀ with hYdef
  have hY : Y ∈ W.AΔ := φA_pow_mem_AΔ W hR.1 e
  let HY : Fin d → Fin d → LetA O n := fun m k =>
    ∑ r ∈ Finset.range M, algebraMap O (LetA O n) (yy k r m) * Y ^ r
  have hφH : ∀ k, ((W.φD T) ^ e) (lA W ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p M • Hh k) =
      ∑ m, HY m k • ((W.φD T) ^ e) (b m) := by
    intro k
    rw [hHe k, Formalism.MainNotions.UnusedSlot80.ArcF.phi_trunc]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [HY, ← hYdef]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

  let E : Fin d → LetA O n := fun m => lA W ^ κ' * ∑ k, aa k * HY m k
  have hrel : ∑ m, (letE a * (E m + W.π₀ * Λ ^ 2 * δ m)) • ((W.φD T) ^ e) (b m) = 0 := by
    have h1 : lA W ^ κ' • ∑ k, aa k • ((W.φD T) ^ e) (lA W ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p M • Hh k) =
        ∑ m, E m • ((W.φD T) ^ e) (b m) := by
      simp only [hφH, Finset.smul_sum, smul_smul, E]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
    have h2 : ∑ m, (E m + W.π₀ * Λ ^ 2 * δ m) • ((W.φD T) ^ e) (b m) = 0 := by
      rw [show ∑ m, (E m + W.π₀ * Λ ^ 2 * δ m) • ((W.φD T) ^ e) (b m) =
          (∑ m, E m • ((W.φD T) ^ e) (b m)) + (W.π₀ * Λ ^ 2) • p by
        simp only [add_smul, Finset.sum_add_distrib, hpδ, Finset.smul_sum, mul_smul], ← h1, ← hpe,
        add_neg_cancel]
    simp only [mul_smul]
    rw [← Finset.smul_sum, h2, smul_zero]
  have hEl : ∀ m, letE a * E m = E m := by
    intro m
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← haal k]; ring_nf; rw [sq, letE_mul_self]
  have hind := indep W hinj hV hs hR hp0 h5 T h3 hmod A hA c' hc' hT b hb.1 e _
    (fun m => W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W a)
      (W.AΔ.add_mem (W.AΔ.mul_mem (lA_mem W κ') (W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (haa k).1
        (W.AΔ.sum_mem fun r _ => W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hY r))))
        (W.AΔ.mul_mem (W.AΔ.mul_mem hR.1 (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.ArcC.lam_mem_AΔ W hR.1 A a e) 2)) (hδ m))))
    (fun m => by rw [← mul_assoc, letE_mul_self]) hrel
  have hEm : ∀ m, E m = -(W.π₀ * Λ ^ 2 * (letE a * δ m)) := by
    intro m
    have := hind m
    rw [mul_add, hEl m] at this
    linear_combination this

  have hHc := hH hCA T hT.1 c'
  have hH5 := hHc.2.2.2.2 d b hb.1 sol hb.2
  have h4 := hHc.2.2.2.1
  choose g' hg' using fun r k m => Formalism.MainNotions.UnusedSlot80.Relay2.int_of_bd W hO2 r (h4 r) _ (hH5.2 k m r)
  let zz : ℕ → Fin d → Fin d → O := fun r k m =>
    ((PD.p : ℕ) : O) ^ (K - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * g' r k m
  have hzz : ∀ r < M, ∀ k m, algebraMap O LL (zz r k m) = (PD.p : LL) ^ K *
      PowerSeries.coeff r ((Matrix.of fun m' k' => PowerSeries.mk fun r' => sol k' r' m' :
        Matrix (Fin d) (Fin d) (PowerSeries LL))⁻¹ k m) := by
    intro r hr k m
    have hle : Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r ≤ K :=
      (Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl hr.le).trans (Nat.le_add_left _ _)
    simp only [zz, map_mul, map_pow, map_natCast, hg']
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  choose ρ hρ using fun k k' =>
    frame_inv_poly' (PD := PD) hinj sol (fun k => (hb.2 k).2) M K yy hyy zz hzz Y k k'
  obtain ⟨ν, hν, hYM⟩ := yM_gen W hTr hCA hR.1 h5p A hA a e
  have hYM' : Y ^ M = W.π₀ * Λ ^ 2 * ν := by rw [hYdef, hMdef, hYM]
  let GY : Fin d → Fin d → LetA O n := fun k m =>
    ∑ r ∈ Finset.range M, algebraMap O (LetA O n) (zz r k m) * Y ^ r
  have hGY : ∀ k m, GY k m ∈ W.AΔ := fun k m => W.AΔ.sum_mem fun r _ =>
    W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hY r)
  have hpK : algebraMap O (LetA O n) (((PD.p : ℕ) : O) ^ (2 * K)) = lA W ^ (2 * K) := by
    rw [map_pow, map_natCast]; rfl
  refine ⟨κ' + 2 * K, fun k₀ => ?_⟩
  set θ : LetA O n := -(∑ m, GY k₀ m * (letE a * δ m)) -
    lA W ^ κ' * ν * ∑ k, aa k * Polynomial.aeval Y (ρ k₀ k) with hθ
  have hθΔ : θ ∈ W.AΔ := W.AΔ.sub_mem (W.AΔ.neg_mem (W.AΔ.sum_mem fun m _ => W.AΔ.mul_mem (hGY k₀ m)
      (W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W a) (hδ m))))
    (W.AΔ.mul_mem (W.AΔ.mul_mem (lA_mem W κ') hν) (W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (haa k).1
      (Formalism.MainNotions.UnusedSlot80.ArcF.aeval_mem_AΔ W hY _)))
  have hkey : lA W ^ (κ' + 2 * K) * aa k₀ = W.π₀ * Λ ^ 2 * θ := by
    have hS1 : ∑ m, GY k₀ m * E m = lA W ^ κ' * ∑ k, aa k * (∑ m, GY k₀ m * HY m k) := by
      simp only [E, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    have hS2 : ∑ k, aa k * (∑ m, GY k₀ m * HY m k) =
        lA W ^ (2 * K) * aa k₀ + Y ^ M * ∑ k, aa k * Polynomial.aeval Y (ρ k₀ k) := by
      have : ∀ k, aa k * (∑ m, GY k₀ m * HY m k) =
          lA W ^ (2 * K) * ((if k₀ = k then 1 else 0) * aa k) + Y ^ M * (aa k * Polynomial.aeval Y (ρ k₀ k)) := by
        intro k
        have h := hρ k₀ k
        simp only [GY, HY] at h ⊢
        rw [h, map_mul, hpK, apply_ite (algebraMap O (LetA O n)), map_one, map_zero]
        ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hS3 : ∑ m, GY k₀ m * E m = -(W.π₀ * Λ ^ 2 * ∑ m, GY k₀ m * (letE a * δ m)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [hEm m]; ring
    rw [hS1, hS2, hYM'] at hS3
    rw [hθ, pow_add]
    linear_combination hS3
  have hlet : ∀ k, algebraMap (LetA O n) W.EE (letE a) * (f - g) k = (f - g) k := by
    intro k
    apply hΛc
    rw [← mul_assoc, mul_comm (algebraMap (LetA O n) W.EE Λ), mul_assoc, (haa k).2, ← map_mul, haal k]
  have hX : letE a * ∑ m, GY k₀ m * (letE a * δ m) = ∑ m, GY k₀ m * (letE a * δ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (GY k₀ m * δ m) * (letE_mul_self (O := O) a)
  have hZ : letE a * ∑ k, aa k * Polynomial.aeval Y (ρ k₀ k) = ∑ k, aa k * Polynomial.aeval Y (ρ k₀ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, haal k]
  have hθl : letE a * θ = θ := by
    rw [hθ]
    linear_combination -hX - (lA W ^ κ' * ν) * hZ
  refine ⟨θ, hθΔ, ?_⟩
  rw [map_one, one_mul]
  apply hΛc
  have hfg : algebraMap (LetA O n) W.EE Λ * (f k₀ - g k₀) = algebraMap (LetA O n) W.EE (aa k₀) := (haa k₀).2
  have hlE : lE W (κ' + 2 * K) = algebraMap (LetA O n) W.EE (lA W ^ (κ' + 2 * K)) := by
    unfold lE lA; rw [map_pow, map_natCast]
  calc algebraMap (LetA O n) W.EE Λ * (lE W (κ' + 2 * K) * (f k₀ - g k₀))
      = lE W (κ' + 2 * K) * (algebraMap (LetA O n) W.EE Λ * (f k₀ - g k₀)) := by ring
    _ = algebraMap (LetA O n) W.EE (lA W ^ (κ' + 2 * K) * aa k₀) := by rw [hfg, hlE, map_mul]
    _ = algebraMap (LetA O n) W.EE Λ * algebraMap (LetA O n) W.EE (letE a * (W.π₀ * Λ) * θ) := by
      rw [hkey, ← map_mul]
      refine congrArg (algebraMap (LetA O n) W.EE) ?_
      conv_lhs => rw [← hθl]
      ring
end Formalism.MainNotions.UnusedSlot80.LevC
