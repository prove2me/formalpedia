-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.pOfSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:16.183133+00:00
-- url     : https://prove2.me/submissions/20bafe7c-bd62-4161-8cfc-cb07462e9290

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_cd.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phi_trunc
import Theorems.hex_2d.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phiA_pow_comp
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_49.hex_8e.Thm_Formalism_MainNotions_LiftingTheory_tr_trunc_int
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_ring
import Theorems.hex_62.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Ex_mono
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem
import Theorems.hex_83.hex_ad.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_int_of_bd
import Theorems.hex_cc.hex_4f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_sig_le
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_9d.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_prod
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
theorem _root_.solution [IsDomain O] (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hR : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5p : 5 ≤ PD.p) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK)
    (c' : ZMod n) (e : ℕ) (hje : A.j ≤ e) (T : LocLat G Qp LL O) (hTc : IsCrys PD T.ρ) (d : ℕ)
    (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (hb : Formalism.MainNotions.ArcLiftingSetup.IsHor W T c' b sol) :
    Formalism.MainNotions.UnusedSlot80.ArcC.POfSec W A c' e T d b sol := by
  intro f hf
  have hl : 2 ≤ PD.p := PD.hp.two_le
  have hsgσ := Formalism.MainNotions.UnusedSlot80.Relay2.sig_le A PD.p
  choose u hu hfu using hf
  have hHc := hH hCA T hTc c'
  have hBd := (hHc.2.2.2.2 d b hb.1 sol hb.2).1
  have h4 := hHc.2.2.2.1
  choose g hg using fun k r m => Formalism.MainNotions.UnusedSlot80.Relay2.int_of_bd W hO2 r (h4 r) _ (hBd k r m)
  let yy : Fin d → ℕ → Fin d → O := fun k r m =>
    ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) * g k r m
  have hyyLL : ∀ k, ∀ r < A.M PD.p, ∀ m, algebraMap O LL (yy k r m) =
      (PD.p : LL) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) * sol k r m := by
    intro k r hr m
    have hle := Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl hr.le
    simp only [yy, map_mul, map_pow, map_natCast, hg]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  choose ta hta tB htB htr using fun r =>
    Formalism.MainNotions.LiftingTheory.tr_trunc_int W hR hCA.2.2 A.j (2 * A.G₀) (A.M PD.p) r hA.2.1
  obtain ⟨uu, huu, hJJ⟩ := Formalism.MainNotions.UnusedSlot80.ArcC.arc_ring W (hTr hCA).2.1 hR.1 h5p A hA (c' + (e : ZMod n)) e hje

  have hterm : ∀ k r m, r < A.M PD.p →
      ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * (((W.φA ^ e) W.π₀) ^ r * algebraMap O (LetA O n) (yy k r m)) =
        ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) *
          (((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
            algebraMap O (LetA O n) (g k r m) * (W.φA ^ (e - A.j)) (ta r)) +
        W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e ^ 2 *
          (((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
            algebraMap O (LetA O n) (yy k r m) * uu * (W.φA ^ (e - A.j)) (tB r)) := by
    intro k r m hr
    have H := congrArg (W.φA ^ (e - A.j)) (htr r)
    rw [map_mul, map_pow, map_natCast, phiA_pow_comp W e A.j hje, map_add, map_mul, map_mul, map_pow,
      map_natCast, hJJ] at H
    have hle := Formalism.MainNotions.UnusedSlot80.Relay2.Ex_mono PD.p hl hr.le
    have hEx : Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r = ⌈(r : ℝ) * PD.p / ((PD.p : ℝ) - 1)⌉₊ := rfl
    have hy' : algebraMap O (LetA O n) (yy k r m) =
        ((PD.p : ℕ) : LetA O n) ^ (Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) *
          algebraMap O (LetA O n) (g k r m) := by
      simp only [yy, map_mul, map_pow, map_natCast]
    have e1 : ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p =
        ((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
          ((PD.p : ℕ) : LetA O n) ^ Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j := by
      rw [← pow_add, Nat.sub_add_cancel hsgσ]
    have e2 : ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) =
        ((PD.p : ℕ) : LetA O n) ^ (Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) - Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r) *
          ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hEx] at hy' e2
    rw [e1, e2]
    linear_combination (((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
        algebraMap O (LetA O n) (yy k r m)) * H +
      (((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
        (W.φA ^ (e - A.j)) (ta r) * ((PD.p : ℕ) : LetA O n) ^ ⌈(r : ℝ) * PD.p / ((PD.p : ℝ) - 1)⌉₊) * hy'

  let E : Fin d → LetA O n := fun k => letE (c' + (e : ZMod n)) * 1 * u k
  let γ : Fin d → LetA O n := fun m => ∑ k, E k * ∑ r ∈ Finset.range (A.M PD.p),
    ((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
      algebraMap O (LetA O n) (g k r m) * (W.φA ^ (e - A.j)) (ta r)
  let gg : Fin d → LetA O n := fun m => ∑ k, E k * ∑ r ∈ Finset.range (A.M PD.p),
    ((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
      algebraMap O (LetA O n) (yy k r m) * uu * (W.φA ^ (e - A.j)) (tB r)
  have hE : ∀ k, E k ∈ W.AΔ := fun k =>
    W.AΔ.mul_mem (W.AΔ.mul_mem (SatPW.letE_mem_AΔ W _) W.AΔ.one_mem) (hu k)
  have hpA : ∀ t : ℕ, ((PD.p : ℕ) : LetA O n) ^ t ∈ W.AΔ := fun t => W.AΔ.pow_mem (W.AΔ.natCast_mem _) t
  have hγ : ∀ m, γ m ∈ W.AΔ := fun m => W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (hE k)
    (W.AΔ.sum_mem fun r _ => W.AΔ.mul_mem (W.AΔ.mul_mem (hpA _) (W.AΔ.algebraMap_mem _))
      (φA_pow_mem_AΔ W (hta r) _))
  have hgg : ∀ m, gg m ∈ W.AΔ := fun m => W.AΔ.sum_mem fun k _ => W.AΔ.mul_mem (hE k)
    (W.AΔ.sum_mem fun r _ => W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.mul_mem (hpA _)
      (W.AΔ.algebraMap_mem _)) huu) (φA_pow_mem_AΔ W (htB r) _))
  have hmain : ∀ m, ∑ k, (((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * E k) *
      ∑ r ∈ Finset.range (A.M PD.p), ((W.φA ^ e) W.π₀) ^ r * algebraMap O (LetA O n) (yy k r m) =
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) * γ m +
        W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e ^ 2 * gg m := by
    intro m
    simp only [γ, gg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r hr => ?_
    have := hterm k r m (Finset.mem_range.1 hr)
    linear_combination E k * this

  obtain ⟨h3, h6⟩ := SatW.ring_clauses W hR
  have hUPi : SatW.UPi PD.p (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) :=
    SatW.UPi.prod _ _ fun s _ => (SatW.UPi_qpow W h3 h6 s).pow _
  obtain ⟨U, hU⟩ := SatW.isUnit_EE_of_UPi W hUPi
  let yv : W.DD T := ∑ m, γ m • ((W.φD T) ^ e) (b m)
  have hyv : yv ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c' e := AddSubgroup.sum_mem _ fun m _ =>
    Formalism.MainNotions.UnusedSlot80.Relay2.Pp_gen W T c' e (hγ m) (hb.1.1 m)
  let x : W.DD T := ((U⁻¹ : W.EEˣ) : W.EE) • yv
  have hΛx : Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x = yv := by
    rw [← algebraMap_smul W.EE (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e) x, ← hU]
    simp only [x, smul_smul, Units.mul_inv, one_smul]
  refine ⟨x, ⟨yv, hyv, by rw [hΛx, one_smul]⟩, Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p), 0,
    fun k => ∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yy k r),
    fun k => ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * E k, fun k => ⟨yy k, hyyLL k, rfl⟩,
    fun k => ⟨W.AΔ.mul_mem (hpA _) (hE k), ?_⟩, ?_⟩
  · rw [map_mul, map_pow, map_natCast, ← hfu k]
    unfold Formalism.MainNotions.ArcLiftingSetup.lE
    ring
  · have hsum : ∑ k, (((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * E k) •
        ((W.φD T) ^ e) (∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yy k r)) =
        ∑ m, (((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) * γ m +
          W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e ^ 2 * gg m) • ((W.φD T) ^ e) (b m) := by
      simp only [phi_trunc, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hmain m, Finset.sum_smul]
    have hfin : Formalism.MainNotions.ArcLiftingSetup.lA W ^ 0 • (Formalism.MainNotions.ArcLiftingSetup.lA W ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p (A.M PD.p) •
        Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • x -
        ∑ k, (((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * E k) •
          ((W.φD T) ^ e) (∑ r ∈ Finset.range (A.M PD.p), W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yy k r))) =
        (W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e ^ 2) •
          ∑ m, (-gg m) • ((W.φD T) ^ e) (b m) := by
      rw [pow_zero, one_smul, hΛx, hsum]
      simp only [yv, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← sub_smul]
      congr 1
      unfold Formalism.MainNotions.ArcLiftingSetup.lA
      ring
    rw [hfin]
    exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_of_mem W T c' e _ (AddSubgroup.sum_mem _ fun m _ =>
      Formalism.MainNotions.UnusedSlot80.Relay2.Pp_gen W T c' e (W.AΔ.neg_mem (hgg m)) (hb.1.1 m))
end Formalism.MainNotions.UnusedSlot80.ArcF
