-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.levGrad_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:32.992342+00:00
-- url     : https://prove2.me/submissions/4a8d9547-153b-4a96-9665-0cb0fa65dba6

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_75.hex_d0.Thm_Formalism_MainNotions_UnusedSlot80_LG_aut_core
import Theorems.hex_da.hex_d3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LG____X_eq_5c7691e58842
import Theorems.hex_af.hex_81.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LG__A_pow_apply_70cfc03d4d40
import Theorems.hex_e6.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_LG_ps_ne
import Theorems.hex_29.hex_76.Thm_Formalism_MainNotions_UnusedSlot80_LG_ps_mul_eq
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_87.hex_7a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_pow_mem_648184663e53
import Theorems.hex_28.hex_ed.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_A__d7c9d5354d52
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
variable [IsDomain O] [CharZero O]
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution {R : Type} [CommRing R] [BinomialRing R] [Algebra R O] (hR : RingP W) (z : R)
    (hz : ((W.χΓ W.gam : Oˣ) : O) = algebraMap R O z) (hz1 : ((PD.p : ℕ) : R) ∣ z - 1) :
    LevGrad W := by
  intro ell s hs
  have hl := two_le (PD := PD)
  set N := PD.p ^ ell with hN
  have h0 := (W.γ₀_X (W.gam ^ N)).1
  have hc1 : coeff 1 (W.γ₀ (W.gam ^ N) X) = algebraMap R O (z ^ N) := by
    rw [(W.γ₀_X (W.gam ^ N)).2, map_pow, Units.val_pow_eq_pow_val, hz, map_pow]
  obtain ⟨m, hm⟩ : ((PD.p : ℕ) : R) ^ (s + 1) ∣ z ^ N - 1 := by
    have := dvd_sub_pow_of_dvd_sub hz1 ell
    rw [one_pow] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  have hc : z ^ N = 1 + ((PD.p : ℕ) : R) ^ (s + 1) * m := by rw [← hm]; ring
  obtain ⟨hA, hB⟩ := aut_core W.φ₀ (W.γ₀ (W.gam ^ N)) PD.p hl (φ₀_X_eq W) (W.γ₀_comm _) h0
    (z ^ N) m (s + 1) hc hc1
  choose Rr hRr using ps_mul_eq W hR s
  have hπ : W.π₀ ∈ W.AΔ := hR.1
  have hpsΔ : ps W s ∈ W.AΔ := ps_mem W hπ s
  have hpsne : ∀ i, ps W s i ≠ 0 := ps_ne W hR s
  have hchi : (chiL W ell : O) = algebraMap R O (z ^ N) := by
    rw [chiL, show ((PD.p : ℤ) ^ ell) = ((N : ℕ) : ℤ) by rw [hN]; push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, hz, map_pow]
  constructor
  · intro g hg
    choose H hH using fun i => hA (g i)
    have key : (W.γA W.gam ^ N) g - g = ps W s * fun i => Rr i * H i := by
      funext i
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [γA_pow_apply, hH i, ← hRr i]
      ring
    refine ⟨fun i => Rr i * H i, ?_, key⟩
    apply cancel_AΔ hpsΔ hpsne
    rw [← key]
    exact Subalgebra.sub_mem _ (γA_pow_mem W _ N hg) hg
  · choose H hH using fun i => hB (ps W s i) (Rr i) (hRr i)
    have key : (W.γA W.gam ^ N) (ps W s) - algebraMap O (LetA O n) (chiL W ell : O) * ps W s =
        ps W s ^ 2 * fun i => H i := by
      funext i
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply]
      rw [γA_pow_apply, hchi, hH i]
    refine ⟨fun i => H i, ?_, key⟩
    apply cancel_AΔ (Subalgebra.pow_mem _ hpsΔ 2) (fun i => pow_ne_zero 2 (hpsne i))
    rw [← key]
    exact Subalgebra.sub_mem _ (γA_pow_mem W _ N hpsΔ)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hpsΔ)
end Formalism.MainNotions.UnusedSlot80.LG
