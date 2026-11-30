-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevE.levB_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:28:02.757265+00:00
-- url     : https://prove2.me/submissions/8a00d2fe-201c-4a75-8511-d5668077f5ad

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_75.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_map
import Theorems.hex_51.hex_97.Thm_Formalism_MainNotions_UnusedSlot80_LevE_resc_resc
import Theorems.hex_5e.hex_64.Thm_Formalism_MainNotions_UnusedSlot80_LevE_resc_map
import Theorems.hex_6d.hex_9a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevE_levB_Q__36b493248ebc
import Theorems.hex_21.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LevE_LB_map
import Theorems.hex_1b.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_LevE_levB_lam_phi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e4.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_resc
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_9c.hex_28.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_rescale
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_up
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_1f.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_phi
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevE
theorem _root_.solution (Ti : Comparison₂ W levB) (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (hp0 : ((PD.p : ℕ) : O) ≠ 0)
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts) (T : LocLat G Qp LL O) (hT : Win W A T)
    (e : ℕ) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) (y : W.DD T) (hy : Formalism.MainNotions.LiftingTheory.InNΔi W T c' y) (m : ℕ)
    (hZ : W.q ^ m • W.φD T (abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y) ∈ W.N T) :
    levB T (c' + ((e + 1 : ℕ) : ZMod n)) ζ ⟨_, hZ⟩ =
      smulS (W.lev (c' + ((e + 1 : ℕ) : ZMod n)) ζ (W.q ^ m * W.φA (abelian₂ W A (c' + (e : ZMod n)) e)))
        (resc ((PD.p : LL) ^ (e + 1)) (fun k => ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ (e + 1))
          (levB T c' 1 ⟨y, hy.1.1⟩ k))) := by
  have hp : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  have hyP : ((W.φD T) ^ e) y ∈ Pp W T c' e := Formalism.MainNotions.UnusedSlot80.Relay2.Pp_phi W T c' e hy
  obtain ⟨z', hz'N, -, hz'e⟩ := Formalism.MainNotions.UnusedSlot80.ArcC.arc_up W hs hR h5 A hA c' hc' e T hT _ hyP
  rw [one_smul] at hz'e
  have hzN : abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) y ∈ W.N T := by rw [hz'e]; exact hz'N.1
  have hB := levB_Qφ Ti hs T hT.1 (c' + ((e + 1 : ℕ) : ZMod n)) ζ ⟨1, by simpa using hζ⟩ ⟨_, hzN⟩ m hZ
  have hi1 : c' + ((e + 1 : ℕ) : ZMod n) - 1 = c' + (e : ZMod n) := by push_cast; ring
  rw [hζ.pow_eq_one, hi1, levB_lam_phi Ti hs hR hp0 h5 A hA c' hc' T hT y hy e hzN] at hB
  obtain ⟨m₀, hm₀⟩ := Ti.hsupp T c' 1 ⟨y, hy.1.1⟩
  set F : ℤ → T.V ⊗[Qp] B := fun k => ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ e)
    (levB T c' 1 ⟨y, hy.1.1⟩ k) with hFdef
  have hLB0 : LB m₀ F := LB_map _ (fun k hk => hm₀ k hk)
  set φ1 : T.V ⊗[Qp] B →ₗ[LL] T.V ⊗[Qp] B := Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V) with hφ1
  set g₀ : PowerSeries LL := W.lev (c' + (e : ZMod n)) 1 (abelian₂ W A (c' + (e : ZMod n)) e) with hg₀
  have s1 : (fun k => φ1 (smulS g₀ (resc ((PD.p : LL) ^ e) F) k)) =
      smulS g₀ (resc ((PD.p : LL) ^ e) (fun k => φ1 (F k))) := by
    rw [← smulS_map φ1 (LB_resc hLB0 _) g₀, ← resc_map φ1 ((PD.p : LL) ^ e) F]
  have hLB2 : LB m₀ (resc ((PD.p : LL) ^ e) (fun k => φ1 (F k))) := LB_resc (LB_map φ1 hLB0) _
  have hLB3 : LB m₀ (resc ((PD.p : LL) ^ (e + 1)) (fun k => φ1 (F k))) := LB_resc (LB_map φ1 hLB0) _
  rw [s1, ← smulS_rescale hLB2 (PD.p : LL) hp g₀, resc_resc, ← pow_succ', ← smulS_mul hLB3] at hB
  have hlev : W.lev (c' + ((e + 1 : ℕ) : ZMod n)) ζ (W.q ^ m * W.φA (abelian₂ W A (c' + (e : ZMod n)) e)) =
      W.lev (c' + ((e + 1 : ℕ) : ZMod n)) ζ (W.q ^ m) * PowerSeries.rescale (PD.p : LL) g₀ := by
    rw [map_mul, Ti.hlevφ _ ζ ⟨1, by simpa using hζ⟩, hζ.pow_eq_one, hi1]
  rw [show (⟨_, hZ⟩ : ↥(W.N T)) = ⟨W.q ^ m • W.φD T ((⟨_, hzN⟩ : ↥(W.N T)) : W.DD T), hZ⟩ from rfl, hB, hlev]
  congr 1
  funext k
  simp only [resc, hFdef, hφ1]
  rw [pow_succ' (Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) e, Module.End.mul_apply]
end Formalism.MainNotions.UnusedSlot80.LevE
