-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.FTool_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:37:38.725263+00:00
-- url     : https://prove2.me/submissions/da0f2089-cfaa-4e9f-9716-fa1846c872f8

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Theorems.hex_aa.hex_c4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_exists_ub
import Theorems.hex_90.hex_99.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_Frobenius_divisibility_unique_solution
import Theorems.hex_2b.hex_d4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_inPN_iff
import Theorems.hex_30.hex_01.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_zero
import Theorems.hex_26.hex_31.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_add
import Theorems.hex_9a.hex_9d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_smul
import Theorems.hex_14.hex_f7.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_clause5
import Theorems.hex_32.hex_2f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_grInj_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_nzd_O
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_c5.hex_b1.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_coc_of
import Theorems.hex_e0.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_inj
import Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_sub
import Theorems.hex_10.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_frobenius_iterate_uniformizer_unit_products
import Theorems.hex_89.hex_15.Thm_Formalism_MainNotions_UnusedSlot80_wach_cocycle_class_mem_latticeFiniteCohomology
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_75.hex_6a.Thm_Formalism_MainNotions_WachCoordinates_Br_finrank_one_of_bij
import Theorems.hex_52.hex_b9.Thm_Formalism_MainNotions_WachCoordinates_Br_qP_pow_mem
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_4e.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM__K_f98d7a627b28
import Theorems.hex_42.hex_10.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
open Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (W : LocWach PD LL O v n)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h7 : Formalism.MainNotions.DeltaInvariantLattices.WachCrystallineExtension W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (h2a : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexFirstProperty W) (h2b : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexSecondProperty W)
    (hres : W.gamK = W.gam → ∀ (T : LocLat G Qp LL O) (pr : ↥(W.wachCocyclesDelta T)) (pr' : ↥(W.divisibleCocycles T)),
      (pr' : W.DD T × W.DD T) = (pr : W.DD T × W.DD T) → resH1 T W.GKs (W.clK T pr) = W.cl T pr')
    (hcomp : IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O)
    (hDR : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (hχ : Formalism.MainNotions.LiftingTheory.CaseA W → ∀ N : ℕ, 0 < N → (((W.χΓ W.gam) ^ N : Oˣ) : O) ≠ 1) : FTool W := by
  intro d T₁ T₂ F b S η m hS T hT hJ hJη M
  obtain ⟨hA, h11, -, ⟨hdom, -, hfrac⟩, -⟩ := hS
  have := hdom
  have hg : W.gamK = W.gam := W.gamK_eq_one hA.2.1 hA.2.2
  have hfr : Module.finrank K₀ K = 1 := finrank_one_of_bij hA.1
  have hp1 : 0 < PD.p - 1 := by omega
  have hM : Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S < (PD.p - 1) * M := Nat.lt_mul_div_succ _ hp1
  obtain ⟨hi, hhi⟩ := exists_ub W hA.1 hDR T hT
  have hJ5 : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T (fun _ => Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S) hi :=
    fun τ i hτ a ha => ⟨hJ i τ hτ a ha, hhi i τ hτ a ha⟩
  let Mi' : ZMod n → ℕ := fun i => if ((i - 1).val + d) % 2 = 0 then η else Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S
  have hJ5' : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T Mi' hi := by
    intro τ i hτ a ha
    refine ⟨?_, hhi i τ hτ a ha⟩
    by_cases hc : ((i - 1).val + d) % 2 = 0
    · have h1 : Formalism.MainNotions.LiftingTheory.Over W τ (i - 1 + 1) := by rw [sub_add_cancel]; exact hτ
      have := hJη (i - 1) τ hc h1 a ha
      simpa [Mi', hc] using this
    · have := hJ i τ hτ a ha
      simpa [Mi', hc] using this
  have h5T := h5 T (fun _ => Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S) hi hT hJ5
  have h5T' := h5 T Mi' hi hT hJ5'
  obtain ⟨hR, hmod⟩ := (h9 T hT hA.2.1 hA.2.2).2.2 hfr
  obtain ⟨c1, c2⟩ := Frobenius_divisibility_unique_solution hR hA.2.1 T hmod _ M hi h5T hM hcomp
  have := hfrac
  have hqη : ∀ c : ZMod n, (c.val + d) % 2 = 0 → ∀ x ∈ W.N T, (letE c : LetA O n) • x = x →
      Formalism.MainNotions.LiftingTheory.qp W ^ η • W.φD T x ∈ W.N T := by
    intro c hc x hx hlet
    have hmem : x ∈ W.Nl T (c + 1 - 1) := by rw [add_sub_cancel_right]; exact ⟨x, hx, hlet⟩
    have := qP_pow_mem hA.2.1 hR (W.N T) (h5T'.1 (c + 1) _ hmem)
    simp only [Mi', add_sub_cancel_right, hc, if_true] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx hDL
    obtain ⟨y, hy, e⟩ := c1 x ⟨hx, hDL.2⟩
    exact ⟨y, hy.1, e⟩
  · intro w hw
    obtain ⟨z, hz, hu⟩ := c2 w (inPN_iff.1 hw)
    exact ⟨z, ⟨inPN_iff.2 hz.1, hz.2⟩, fun z' hz' => hu z' ⟨inPN_iff.1 hz'.1, hz'.2⟩⟩
  · intro i x _ hx2
    refine ⟨fun hy => ?_, fun hpol => ?_⟩
    · obtain ⟨mm, ⟨hm, hφm⟩, -⟩ := c2 _ (inPN_iff.1 hy)
      have hzeq : (x : W.DD T × W.DD T).2 = W.γD T W.gamK mm - mm := by
        refine inPM_inj hR c1 c2 (inPN_iff.1 hx2) (inPM_sub (inPM_γK hR hg hm) hm) ?_
        rw [← coc_of x, map_sub, W.φγ_comm, ← hφm, map_sub]
        abel
      exact (((h2a T hT).2 hA.2.1 hA.2.2).2 x).2 ⟨mm, inPM_Δ hR hm, Prod.ext hφm.symm hzeq⟩
    · obtain ⟨k, k', hk⟩ := hpol
      refine wach_cocycle_class_mem_latticeFiniteCohomology W hA.2.1 hA.2.2 hfr h7 h9 h2b (hres hg) T hT M (Nat.mul_pos hp1 (Nat.succ_pos _)) x
        ?_ _ (Submonoid.pow_mem _ (Submonoid.prod_mem _ fun j _ =>
          frobenius_iterate_uniformizer_unit_products W hA.2.1 hA.2.2 hfr h9 T hT j) k') hk
      obtain ⟨y, hy, hΔ, e⟩ := hx2
      exact ⟨y, ⟨hy, hΔ⟩, e⟩
  · intro c x hc hx hlet
    have key : ∀ y ∈ W.φpull T,
        Formalism.MainNotions.LiftingTheory.qp W ^ η • ((letE (c + 1) : LetA O n) • y) ∈ W.N T := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨y0, hy0, rfl⟩ := hy
        have hφe : W.φA (letE c : LetA O n) = letE (c + 1) := by
          have := φA_letE (W := W) (c + 1)
          simpa only [add_sub_cancel_right] using this
        have e : (letE (c + 1) : LetA O n) • W.φD T y0 = W.φD T ((letE c : LetA O n) • y0) := by
          rw [φD_smulA, hφe]
        have hmem : (letE c : LetA O n) • y0 ∈ W.Nl T (c + 1 - 1) := by
          rw [add_sub_cancel_right]; exact ⟨y0, hy0, rfl⟩
        have := qP_pow_mem hA.2.1 hR (W.N T) (h5T'.1 (c + 1) _ hmem)
        simp only [Mi', add_sub_cancel_right, hc, if_true] at this
        rw [e]
        exact this
      | zero => rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
      | add y y' _ _ hy hy' => rw [smul_add, smul_add]; exact Submodule.add_mem _ hy hy'
      | smul a y _ hy =>
        rw [smul_comm (letE (c + 1) : LetA O n) a y, smul_comm (Formalism.MainNotions.LiftingTheory.qp W ^ η) a]
        exact Submodule.smul_mem _ _ hy
    have := key x hx
    rwa [hlet] at this
  · intro c w z hc hw htr
    exact clause5 hA hR (p_nzd_O W (IsFractionRing.injective O LL)) hT hmod hM h11 h5T (hqη c hc) c1 c2
      ((h2a T hT).2) (grInj_of h9 PD.hp hχ) hw htr
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
