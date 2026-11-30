-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivC.univNN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:30.07999+00:00
-- url     : https://prove2.me/submissions/7111ceef-482d-4f4a-ae95-c530e94b534a

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem
import Theorems.hex_a7.hex_b8.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_dvO_mem_FilS
import Theorems.hex_7c.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnDen_eq
import Theorems.hex_5d.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnNum_eq
import Theorems.hex_72.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_nnNum_mem
import Theorems.hex_6e.hex_eb.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_lam_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivC
theorem _root_.solution : Formalism.MainNotions.ArcLiftingSetup.UnivNNCore W := by
  intro hCA _ A hA c hc T hT d b sol hb c₀ hup g hg
  have hbm : ∀ m, Formalism.MainNotions.LiftingTheory.InNΔi W T (c - ((A.len c : ℕ) : ZMod n)) (b m) := hb.1.1
  refine ⟨fun k => ?_, 0, 1, fun _ => g, fun _ => c₀,
    fun _ s => αNN A.G₀ A.S (A.ty (c - (s : ZMod n))), fun _ => ⟨?_, ?_⟩, fun k => ?_⟩
  ·
    obtain ⟨u, hu, hgu⟩ := hg
    set R := ∏ s ∈ Finset.range (A.len c),
        Formalism.MainNotions.ArcLiftingSetup.ps W s ^ (A.Hs c (A.len c) s - dExp (A.ty (c - (s : ZMod n)))) with hRdef
    have hR : R ∈ W.AΔ := Subalgebra.prod_mem _ fun s _ => Subalgebra.pow_mem _ (ps_mem W s) _
    refine ⟨R * Formalism.MainNotions.ArcLiftingSetup.nnNum W A c * u * algebraMap O (LetA O n) (c₀ k),
      W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.mul_mem hR (nnNum_mem W A c)) hu) (W.AΔ.algebraMap_mem _), ?_⟩
    show algebraMap (LetA O n) W.EE (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A c (A.len c)) * (g * algebraMap O W.EE (c₀ k)) = _
    rw [lam_eq W A hA c hc, IsScalarTower.algebraMap_apply O (LetA O n) W.EE (c₀ k)]
    simp only [map_mul, map_one] at hgu ⊢
    linear_combination (algebraMap (LetA O n) W.EE R *
      algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) (c₀ k))) * hgu
  ·
    show Formalism.MainNotions.ArcLiftingSetup.InFr W c _ _ g
    have h1 : ∏ s ∈ Finset.range (A.len c),
        Formalism.MainNotions.ArcLiftingSetup.ps W s ^ (αNN A.G₀ A.S (A.ty (c - (s : ZMod n)))).toNat = Formalism.MainNotions.ArcLiftingSetup.nnNum W A c := by
      rw [nnNum_eq]
      refine Finset.prod_congr rfl fun s _ => ?_
      congr 1
      cases A.ty (c - (s : ZMod n)) <;> simp only [αNN, nExp] <;> omega
    have h2 : ∏ s ∈ Finset.range (A.len c),
        Formalism.MainNotions.ArcLiftingSetup.ps W s ^ (-(αNN A.G₀ A.S (A.ty (c - (s : ZMod n))))).toNat = Formalism.MainNotions.ArcLiftingSetup.nnDen W A c := by
      rw [nnDen_eq]
      refine Finset.prod_congr rfl fun s _ => ?_
      congr 1
      cases A.ty (c - (s : ZMod n)) <;> simp only [αNN, dExp] <;> omega
    rw [h1, h2]
    exact hg
  ·
    intro s hs
    show Formalism.MainNotions.ArcLiftingSetup.dvO W T (A.len c) b c₀ ∈
      Formalism.MainNotions.ArcLiftingSetup.FilS W T c s (-(αNN A.G₀ A.S (A.ty (c - (s : ZMod n)))))
    have hok := hA.2.2.2.2.1 (c - (s : ZMod n))
    have hwin : ∀ τ, Formalism.MainNotions.LiftingTheory.Over W τ (c - (s : ZMod n)) → ∀ a, IsJumpV PD T.ρ τ a →
        a ∈ (A.ty (c - (s : ZMod n))).win A.G₀ A.S A.η := fun τ hτ a ha => hT.2 _ τ hτ a ha
    have hups := hup s hs
    revert hok hwin hups
    cases A.ty (c - (s : ZMod n)) with
    | thin =>
      intro _ hwin _
      refine dvO_mem_FilS W hCA T c (A.len c) s hs b hbm c₀ _ fun τ hτ a ha => ?_
      have := hwin τ hτ a ha
      simp only [Formalism.MainNotions.LocalTheoryWindows.LT.win, Set.mem_Icc] at this
      simp only [αNN]
      omega
    | up bs =>
      intro _ _ hups
      have := hups bs rfl
      simpa only [αNN, neg_neg] using this
    | down bs =>
      intro hok hwin _
      refine dvO_mem_FilS W hCA T c (A.len c) s hs b hbm c₀ _ fun τ hτ a ha => ?_
      have := hwin τ hτ a ha
      simp only [Formalism.MainNotions.LocalTheoryWindows.LT.ok] at hok
      simp only [Formalism.MainNotions.LocalTheoryWindows.LT.win, Set.mem_union, Set.mem_Icc] at this
      simp only [αNN]
      omega
  · simp [Formalism.MainNotions.ArcLiftingSetup.lE]
end Formalism.MainNotions.UnusedSlot80.UnivC
