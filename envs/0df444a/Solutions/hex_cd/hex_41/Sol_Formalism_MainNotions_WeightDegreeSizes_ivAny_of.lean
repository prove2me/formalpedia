-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.ivAny_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:32:22.944839+00:00
-- url     : https://prove2.me/submissions/1f2f30b8-b2b0-4737-ab7f-344cc82df544

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_4d.hex_3d.Thm_Formalism_MainNotions_WeightDegreeSizes_vAdd_lpow
import Theorems.hex_34.hex_d7.Thm_Formalism_MainNotions_WeightDegreeSizes_h11
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
open NumberField IsDedekindDomain
variable {D}
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {L : SizeData₂ D} {Z : JumpSetsAlt.Prov D} {Y : LocF D} (T : TieIV Z Y) (h : AdmIV L T) : ExponentIndexAnyExponents L Z Y := by
  obtain ⟨hAdd, hExp, hJw, hD8, hL31, hLat, hB, hDual⟩ := h
  intro J hJ j hj w hw
  have hj' := Finset.mem_Icc.mp hj
  obtain ⟨fT, fZ, fH, sZ, sH, rk⟩ := hLat j hj w hw
  set μ := D.what₂.muAt w with hμ
  set l := D.what₂.places.resChar w with hl
  set k := J j l + dualExp D w with hk
  have hn : (((l : ℕ) : 𝓞 D.what₂.LL) ^ k) ≠ 0 := by
    refine pow_ne_zero _ ?_
    intro h0
    have : ((l : ℕ) : D.what₂.LL) = 0 := by
      have := congrArg (fun t : 𝓞 D.what₂.LL => (t : D.what₂.LL)) h0
      simpa using this
    exact (Nat.cast_ne_zero.mpr (D.what₂.places.resChar_prime w).ne_zero) this
  have hloc : ∀ y ∈ MtZ D μ j, ∃ s : 𝓞 D.what₂.LL, s ∉ (D.plEq w).asIdeal ∧
      s • ((l : ℕ) : 𝓞 D.what₂.LL) ^ k • y ∈ MtDualZ D μ j := by
    intro y hy
    obtain ⟨hyO, hyV⟩ := hy
    let x : MtO D μ j := ⟨y, hyO⟩
    let x' : MtO D μ j := (((l : ℕ) : 𝓞 D.what₂.LL) ^ J j l) • x
    have hx'V : (x' : D.what₂.MtL μ j) ∈ Idx.TjV D μ j := by
      show ((((l : ℕ) : 𝓞 D.what₂.LL) ^ J j l) • y) ∈ Idx.TjV D μ j
      rw [Idx.smul_def]
      exact (Idx.TjV D μ j).smul_mem _ hyV
    have hMD := h11 T hB hj hw (hJ j hj) x hyV
    obtain ⟨s, hs, hsx⟩ := hDual j hj w hw x' hx'V hMD
    refine ⟨s, hs, ?_⟩
    have e : ((l : ℕ) : 𝓞 D.what₂.LL) ^ k • y =
        ((l : ℕ) : 𝓞 D.what₂.LL) ^ dualExp D w • (x' : D.what₂.MtL μ j) := by
      show _ = ((l : ℕ) : 𝓞 D.what₂.LL) ^ dualExp D w • ((((l : ℕ) : 𝓞 D.what₂.LL) ^ J j l) • y)
      rw [smul_smul, ← pow_add, hk, add_comm]
    rw [e]
    exact hsx
  have hspan : Submodule.span D.what₂.LL (Idx.TjL D μ j : Set (D.what₂.MtL μ j)) =
      Submodule.span D.what₂.LL (MtZ D μ j : Set (D.what₂.MtL μ j)) := by
    rw [sZ]; rfl
  have hrk : Module.finrank D.what₂.LL (Submodule.span D.what₂.LL (MtZ D μ j : Set (D.what₂.MtL μ j))) = D.what₂.D0 := by
    rw [sZ]; exact rk
  have i1 := hExp D.what₂.LL (D.what₂.MtL μ j) (D.plEq w) (MtZ D μ j) (MtDualZ D μ j) _ D.what₂.D0 fZ fH (sZ.trans sH.symm)
    hrk hn hloc
  have i2 := hAdd D.what₂.LL (D.what₂.MtL μ j) (D.plEq w) (Idx.TjL D μ j) (MtZ D μ j) (MtDualZ D μ j) fT fZ fH hspan
    (sZ.trans sH.symm)
  rw [vAdd_lpow] at i1
  have hjw := hJw μ j w hj'.1 hj'.2
  have hd8 := hD8 j hj w hw
  unfold Idx.jwIdx at hjw
  rw [hL31 j hj w hw] at hjw
  rw [hjw, i2]
  unfold ixW at hd8
  unfold ur at hd8 ⊢
  have i1' : ((Formalism.HermitianLatticesTheory.lidx (D.plEq w).asIdeal (MtZ D μ j) (MtDualZ D μ j) : ℤ) : ℝ) ≤
      (D.what₂.D0 : ℝ) * ((D.what₂.places.ramIdx w : ℝ) * (k : ℝ)) := by exact_mod_cast i1
  have hkR : (k : ℝ) = (J j l : ℝ) + (padicValNat l (D.mem D.u₀).C.DGam : ℝ) +
      (if ∃ i, l = D.host.g i then 2 * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 else 0) := by
    rw [hk]; unfold dualExp; rw [← hl]
    push_cast
    split_ifs <;> simp [add_assoc]
  push_cast
  rw [← hd8]
  show _ ≤ (D.what₂.places.ramIdx w : ℝ) * ((D.what₂.etaJ j w : ℝ) + (D.what₂.D0 : ℝ) *
      ((J j l : ℝ) + (padicValNat l (D.mem D.u₀).C.DGam : ℝ) +
        (if ∃ i, l = D.host.g i then 2 * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 else 0)))
  rw [← hkR]
  nlinarith [i1']
end Formalism.MainNotions.WeightDegreeSizes
