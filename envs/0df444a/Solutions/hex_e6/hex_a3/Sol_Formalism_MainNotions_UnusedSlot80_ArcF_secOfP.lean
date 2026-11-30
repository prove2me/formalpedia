-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.secOfP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:20:44.007362+00:00
-- url     : https://prove2.me/submissions/af633943-a89d-43bb-92eb-d7ce2a8bc9b8

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_letter_of_Nl
import Theorems.hex_cd.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phi_trunc
import Theorems.hex_38.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_tr_mono
import Theorems.hex_82.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_yM_mem
import Theorems.hex_f7.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_Pp_repr
import Theorems.hex_a6.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_frame_inv_poly
import Theorems.hex_a0.hex_ff.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF_aeval_mem_A__a8d8613f7e9a
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Ex_mono
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem
import Theorems.hex_83.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_int_of_bd
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_9d.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_prod
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcF
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hR : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5p : 5 ≤ PD.p) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK)
    (c' : ZMod n) (e : ℕ) (hje : A.j ≤ e) (T : LocLat G Qp LL O) (hTc : IsCrys PD T.ρ) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (hb : Formalism.MainNotions.ArcLiftingSetup.IsHor W T c' b sol) :
    Formalism.MainNotions.UnusedSlot80.ArcC.SecOfP W A c' e T d b sol := by
  intro x hx
  have hl : 2 ≤ PD.p := PD.hp.two_le
  obtain ⟨yP, hyP, hyx⟩ := hx
  rw [one_smul] at hyx
  obtain ⟨β₀, hβ₀, hyβ⟩ := Pp_repr W T c' e b hb.1 yP hyP
  have hbl : ∀ m, (letE c' : LetA O n) • b m = b m := fun m => letter_of_Nl W T c' (hb.1.1 m).2
  have hφl : ∀ m, (letE (c' + (e : ZMod n)) : LetA O n) • ((W.φD T) ^ e) (b m) = ((W.φD T) ^ e) (b m) :=
    fun m => φD_pow_letter W T c' (b m) (hbl m) e
  let β : Fin d → LetA O n := fun m => letE (c' + (e : ZMod n)) * β₀ m
  have hβ : ∀ m, β m ∈ W.AΔ := fun m => W.AΔ.mul_mem (SatPW.letE_mem_AΔ W _) (hβ₀ m)
  have hΛx : Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x = ∑ m, β m • ((W.φD T) ^ e) (b m) := by
    rw [hyx, hyβ]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [β, mul_smul]
    rw [smul_comm, hφl]

  have hHc := hH hCA T hTc c'
  have hH5 := hHc.2.2.2.2 d b hb.1 sol hb.2
  have h4 := hHc.2.2.2.1
  choose g hg using fun k r m => Formalism.MainNotions.UnusedSlot80.Relay2.int_of_bd W hO2 r (h4 r) _ (hH5.1 k r m)
  choose g' hg' using fun r k m => Formalism.MainNotions.UnusedSlot80.Relay2.int_of_bd W hO2 r (h4 r) _ (hH5.2 k m r)
  let κ : ℕ := Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p)
  let yy : Fin d → ℕ → Fin d → O := fun k r m =>
    ((PD.p : ℕ) : O) ^ (κ - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * g k r m
  let zz : ℕ → Fin d → Fin d → O := fun r k m =>
    ((PD.p : ℕ) : O) ^ (κ - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * g' r k m
  have hyy : ∀ k, ∀ r < A.M PD.p, ∀ m, algebraMap O LL (yy k r m) = (PD.p : LL) ^ κ * sol k r m := by
    intro k r hr m
    have hle := Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl hr.le
    simp only [yy, map_mul, map_pow, map_natCast, hg]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have hzz : ∀ r < A.M PD.p, ∀ k m, algebraMap O LL (zz r k m) = (PD.p : LL) ^ κ *
      PowerSeries.coeff r ((Matrix.of fun m' k' => PowerSeries.mk fun r' => sol k' r' m' :
        Matrix (Fin d) (Fin d) (PowerSeries LL))⁻¹ k m) := by
    intro r hr k m
    have hle := Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl hr.le
    simp only [zz, map_mul, map_pow, map_natCast, hg']
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

  set Y : LetA O n := (W.φA ^ e) W.π₀ with hYdef
  have hY : Y ∈ W.AΔ := φA_pow_mem_AΔ W hR.1 e
  set D : LetA O n := W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e ^ 2 with hDdef
  choose a₁ ha₁ a₂ ha₂ htm using fun r => tr_mono W hR hTr hCA h5p A hA (c' + (e : ZMod n)) e hje r
  obtain ⟨ν, hν, hYM⟩ := yM_mem W hR hTr hCA h5p A hA (c' + (e : ZMod n)) e hje
  choose ρ hρ using fun m m' => frame_inv_poly hinj sol (fun k => (hb.2 k).2) (A.M PD.p) κ yy hyy zz hzz Y m m'
  let HY : Fin d → Fin d → LetA O n := fun m k =>
    ∑ r ∈ Finset.range (A.M PD.p), algebraMap O (LetA O n) (yy k r m) * Y ^ r
  let GY : Fin d → Fin d → LetA O n := fun k m' =>
    ∑ r ∈ Finset.range (A.M PD.p), algebraMap O (LetA O n) (zz r k m') * Y ^ r
  let Γ : Fin d → Fin d → LetA O n := fun k m' =>
    ∑ r ∈ Finset.range (A.M PD.p), algebraMap O (LetA O n) (g' r k m') * a₁ r
  let Ξ : Fin d → Fin d → LetA O n := fun k m' =>
    ∑ r ∈ Finset.range (A.M PD.p), algebraMap O (LetA O n) (zz r k m') * a₂ r
  have hpA : ∀ t : ℕ, ((PD.p : ℕ) : LetA O n) ^ t ∈ W.AΔ := fun t => W.AΔ.pow_mem (W.AΔ.natCast_mem _) t
  have hHY : ∀ m k, HY m k ∈ W.AΔ := fun m k => W.AΔ.sum_mem fun r _ =>
    W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hY r)
  have hΓ : ∀ k m', Γ k m' ∈ W.AΔ := fun k m' => W.AΔ.sum_mem fun r _ =>
    W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (ha₁ r)
  have hΞ : ∀ k m', Ξ k m' ∈ W.AΔ := fun k m' => W.AΔ.sum_mem fun r _ =>
    W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (ha₂ r)

  have hT1 : ∀ k m', ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * GY k m' =
      ((PD.p : ℕ) : LetA O n) ^ κ * Γ k m' + D * Ξ k m' := by
    intro k m'
    simp only [GY, Γ, Ξ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle := Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl (Finset.mem_range.1 hr).le
    have hz : algebraMap O (LetA O n) (zz r k m') = ((PD.p : ℕ) : LetA O n) ^
        (κ - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * algebraMap O (LetA O n) (g' r k m') := by
      simp only [zz, map_mul, map_pow, map_natCast]
    have e2 : ((PD.p : ℕ) : LetA O n) ^ κ = ((PD.p : ℕ) : LetA O n) ^
        (κ - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [e2]
    linear_combination (algebraMap O (LetA O n) (zz r k m')) * htm r +
      (((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r * a₁ r) * hz

  let aa : Fin d → LetA O n := fun k => ∑ m', Γ k m' * β m'
  have haa : ∀ k, aa k ∈ W.AΔ := fun k => W.AΔ.sum_mem fun m' _ => W.AΔ.mul_mem (hΓ k m') (hβ m')
  have haal : ∀ k, letE (c' + (e : ZMod n)) * 1 * aa k = aa k := by
    intro k
    simp only [aa, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [β]
    linear_combination (Γ k m' * β₀ m') * (letE_mul_self (O := O) (c' + (e : ZMod n)))
  obtain ⟨h3, h6⟩ := SatW.ring_clauses W hR
  have hUPi : SatW.UPi PD.p (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) :=
    SatW.UPi.prod _ _ fun s _ => (SatW.UPi_qpow W h3 h6 s).pow _
  obtain ⟨U, hU⟩ := SatW.isUnit_EE_of_UPi W hUPi
  have hcoef : ∀ k, algebraMap (LetA O n) W.EE (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) *
      (((U⁻¹ : W.EEˣ) : W.EE) * algebraMap (LetA O n) W.EE (aa k)) = algebraMap (LetA O n) W.EE (aa k) := by
    intro k
    rw [← hU, ← mul_assoc, Units.mul_inv, one_mul]

  let w : Fin d → LetA O n := fun m =>
    (∑ m', (∑ k, HY m k * Ξ k m') * β m') -
      ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * ν * ∑ m', Polynomial.aeval Y (ρ m m') * β m'
  have hw : ∀ m, w m ∈ W.AΔ := fun m => W.AΔ.sub_mem
    (W.AΔ.sum_mem fun m' _ => W.AΔ.mul_mem (W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (hHY m k) (hΞ k m'))
      (hβ m'))
    (W.AΔ.mul_mem (W.AΔ.mul_mem (hpA _) hν) (W.AΔ.sum_mem fun m' _ =>
      W.AΔ.mul_mem (aeval_mem_AΔ W hY _) (hβ m')))
  have hkey : ∀ m, ((PD.p : ℕ) : LetA O n) ^ κ * (((PD.p : ℕ) : LetA O n) ^ κ *
      ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * β m - ∑ k, aa k * HY m k) = D * w m := by
    intro m
    have A1 : ((PD.p : ℕ) : LetA O n) ^ κ * ∑ k, aa k * HY m k =
        (∑ m', ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (∑ k, HY m k * GY k m') * β m') -
          D * ∑ m', (∑ k, HY m k * Ξ k m') * β m' := by
      have L : ((PD.p : ℕ) : LetA O n) ^ κ * ∑ k, aa k * HY m k =
          ∑ m', ∑ k, ((PD.p : ℕ) : LetA O n) ^ κ * Γ k m' * β m' * HY m k := by
        simp only [aa, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun k _ => by ring
      have R : (∑ m', ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (∑ k, HY m k * GY k m') * β m') -
          D * ∑ m', (∑ k, HY m k * Ξ k m') * β m' =
          ∑ m', ∑ k, (((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (HY m k * GY k m') * β m' -
            D * (HY m k * Ξ k m') * β m') := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [L, R]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(HY m k * β m')) * hT1 k m'
    have A2 : ∑ m', ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (∑ k, HY m k * GY k m') * β m' =
        ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * ((PD.p : ℕ) : LetA O n) ^ (2 * κ) * β m +
          ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * Y ^ A.M PD.p *
            ∑ m', Polynomial.aeval Y (ρ m m') * β m' := by
      have h1 : ∀ m', ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (∑ k, HY m k * GY k m') * β m' =
          ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * ((PD.p : ℕ) : LetA O n) ^ (2 * κ) *
            ((if m = m' then 1 else 0) * β m') +
          ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * Y ^ A.M PD.p * (Polynomial.aeval Y (ρ m m') * β m') := by
        intro m'
        have := hρ m m'
        simp only [HY, GY] at this ⊢
        rw [this, map_mul, map_pow, map_natCast, apply_ite (algebraMap O (LetA O n)), map_one, map_zero]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun m' _ => h1 m', Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [w]
    linear_combination -A1 - A2 -
      (((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * ∑ m', Polynomial.aeval Y (ρ m m') * β m') * hYM
  refine ⟨fun k => ((U⁻¹ : W.EEˣ) : W.EE) * algebraMap (LetA O n) W.EE (aa k),
    fun k => ⟨aa k, haa k, by rw [hcoef k, haal k]⟩, κ, κ,
    fun k => ∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yy k r), aa,
    fun k => ⟨yy k, hyy k, rfl⟩, fun k => ⟨haa k, hcoef k⟩, ?_⟩
  have hsum : ∑ k, aa k • ((W.φD T) ^ e)
      (∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yy k r)) =
      ∑ m, (∑ k, aa k * HY m k) • ((W.φD T) ^ e) (b m) := by
    simp only [phi_trunc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [HY, ← hYdef]
    congr 1
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hfin : Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ • (Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ • Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e •
      (Formalism.MainNotions.ArcLiftingSetup.lA W ^ A.σ PD.p • x) - ∑ k, aa k • ((W.φD T) ^ e)
        (∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yy k r))) =
      D • ∑ m, w m • ((W.φD T) ^ e) (b m) := by
    rw [hsum, smul_comm (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e), hΛx]
    simp only [Finset.smul_sum]
    rw [← Finset.sum_sub_distrib]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_smul]
    rw [← sub_smul, smul_smul, ← hkey m]
    congr 1
    unfold Formalism.MainNotions.ArcLiftingSetup.lA
    ring
  rw [hfin]
  exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_of_mem W T c' e _ (AddSubgroup.sum_mem _ fun m _ =>
    Formalism.MainNotions.UnusedSlot80.Relay2.Pp_gen W T c' e (hw m) (hb.1.1 m))
end Formalism.MainNotions.UnusedSlot80.ArcF
