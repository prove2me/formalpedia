-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.repVV_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:55:56.902543+00:00
-- url     : https://prove2.me/submissions/073069b8-42e5-41a5-84cc-256d6cbddd56

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_84.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lA_mem
import Theorems.hex_c5.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lin_sub_id
import Theorems.hex_51.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_horTr_unique
import Theorems.hex_2e.hex_ed.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_horTr_scale
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_KL_lA_mem
import Theorems.hex_76.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_smul
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
variable {T b sol}
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL)) {c' : ZMod n} {e M : ℕ}
    {Λ : LetA O n} {x y : W.DD T} {f g : Fin d → W.EE}
    (h1 : RepVV W T c' e M Λ b sol x f) (h2 : RepVV W T c' e M Λ b sol y g) :
    RepVV W T c' e M Λ b sol (x - y) (f - g) := by
  obtain ⟨κ1, κ1', H1, a1, hH1, ha1, hD1⟩ := h1
  obtain ⟨κ2, κ2', H2, a2, hH2, ha2, hD2⟩ := h2
  have hH : ∀ k, lA W ^ κ1 • H2 k = lA W ^ κ2 • H1 k := by
    intro k
    have e1 := horTr_scale W T b sol (hH1 k) κ2
    have e2 := horTr_scale W T b sol (hH2 k) κ1
    rw [add_comm κ2 κ1] at e2
    exact horTr_unique W T b sol hinj e2 e1
  refine ⟨κ1 + κ2, κ1' + κ2', fun k => lA W ^ κ2 • H1 k, fun k => a1 k - a2 k,
    fun k => by simpa using horTr_scale W T b sol (hH1 k) κ2,
    fun k => ⟨W.AΔ.sub_mem (ha1 k).1 (ha2 k).1, ?_⟩, ?_⟩
  · rw [Pi.sub_apply, mul_sub, (ha1 k).2, (ha2 k).2, map_sub]
  · set S1 := ∑ k, a1 k • ((W.φD T) ^ e) (H1 k)
    set S2 := ∑ k, a2 k • ((W.φD T) ^ e) (H2 k)
    have hS : ∑ k, (a1 k - a2 k) • ((W.φD T) ^ e) (lA W ^ κ2 • H1 k) =
        lA W ^ κ2 • S1 - lA W ^ κ1 • S2 := by
      simp only [S1, S2, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_smul]
      congr 1
      · rw [Relay2.φpow_lsmul, smul_comm]
      · rw [← hH k, Relay2.φpow_lsmul, smul_comm]
    have e1 : lA W ^ (κ1' + κ2') • (lA W ^ (κ1 + κ2) • Λ • (x - y) -
        ∑ k, (a1 k - a2 k) • ((W.φD T) ^ e) (lA W ^ κ2 • H1 k)) =
        lA W ^ (κ2' + κ2) • (lA W ^ κ1' • (lA W ^ κ1 • Λ • x - S1)) -
          lA W ^ (κ1' + κ1) • (lA W ^ κ2' • (lA W ^ κ2 • Λ • y - S2)) := by
      rw [hS]
      exact lin_sub_id (lA W) Λ κ1 κ1' κ2 κ2' x y S1 S2
    rw [e1]
    exact Relay2.inMultiple_sub W T c' e _ (Relay2.inMultiple_smul W T c' e _ (W.AΔ.pow_mem (lA_mem W) _) hD1)
      (Relay2.inMultiple_smul W T c' e _ (W.AΔ.pow_mem (lA_mem W) _) hD2)
end Formalism.MainNotions.UnusedSlot80.UnivF
