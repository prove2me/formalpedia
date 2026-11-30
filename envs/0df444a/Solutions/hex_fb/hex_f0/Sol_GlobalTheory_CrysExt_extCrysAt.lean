-- Prove2me | solution 1 for GlobalTheory.CrysExt.extCrysAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:16:56.087754+00:00
-- url     : https://prove2.me/submissions/b514ee01-cf8a-46b4-87b7-42eb88661597

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_4d.hex_5e.Thm_GlobalTheory_CrysExt_exists_lattice
import Theorems.hex_72.hex_e1.Thm_GlobalTheory_CrysExt_isDR_trivial
import Theorems.hex_91.hex_2f.Thm_GlobalTheory_CrysExt_finrank_fildR_trivial
import Theorems.hex_41.hex_59.Thm_GlobalTheory_CrysExt_finrank_ext
import Theorems.hex_ab.hex_9d.Thm_GlobalTheory_CrysExt_isCrystalline_iff_mem_H1f
import Theorems.hex_10.hex_45.Thm_GlobalTheory_CrysExt_finrank_add_of_exact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


attribute [local simp] GlobalTheory.CrysExt.incl_tmul

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrysExt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N TensorProduct Module GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
namespace GlobalTheory.CrysExt
theorem _root_.solution [CompactSpace G] [TopologicalSpace Qp] [CharZero Qp] [TopologicalSpace LL] (O : Type)
    [CommRing O] [Algebra O LL] (hO : GoodO (Qp := Qp) LL O) (hF : Formalism.MainNotions.LocalSituation.fontCore PD)
    (hS : GlobalTheory.IndefiniteRowSideFullHecke.JumpMultiplicityDual.StrictCore PD LL O) {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL)) : ExtCrysAt PD emb := by
  intro V _ _ _ _ _ _ _ _ _ ρ hρ hV W _ _ _ _ ρ' i p h c hc
  have hO' := hO
  obtain ⟨⟨_, _, _⟩, _, _, _, hop⟩ := hO'
  refine ⟨isCrystalline_iff_mem_H1f PD hV h c hc, fun hW j U hU τ hτ a => ?_⟩
  haveI := (finrank_ext h).1
  letI : Module O V := Module.compHom V (algebraMap O LL)
  haveI : IsScalarTower O LL V := ⟨fun x y z => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  letI : Module O W := Module.compHom W (algebraMap O LL)
  haveI : IsScalarTower O LL W := ⟨fun x y z => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  letI : TopologicalSpace W := moduleTopology LL W
  haveI : IsModuleTopology LL W := ⟨rfl⟩
  haveI : ContinuousSMul LL W := IsModuleTopology.toContinuousSMul LL W
  haveI : ContinuousAdd W := IsModuleTopology.toContinuousAdd LL W
  have hρ' : ∀ y, Continuous fun g => ρ' g y := by
    intro y
    obtain ⟨e, he1, he⟩ := hc
    obtain ⟨x, hx⟩ := (h.2.1 (y - p y • e)).1 (by simp [he1])
    have hi : Continuous i := IsModuleTopology.continuous_of_linearMap i
    have : (fun g => ρ' g y) = fun g => i (ρ g x) + p y • (e + i ((c : G → V) g)) := by
      funext g
      rw [h.2.2.2.1, hx, ← he, map_sub, map_smul, sub_add_cancel]
    rw [this]
    exact (hi.comp (hρ x)).add ((continuous_const.add (hi.comp c.2.1)).const_smul _)
  have hT : ∀ y : LL, Continuous fun g => Representation.trivial LL G LL g y := fun y => continuous_const
  obtain ⟨L₀⟩ := exists_lattice hop ρ hρ
  obtain ⟨L₁⟩ := exists_lattice hop ρ' hρ'
  obtain ⟨L₂⟩ := exists_lattice hop (Representation.trivial LL G LL) hT
  obtain ⟨-, -, d₀⟩ := hF LL O hO { V := V, ρ := ρ, cont := hρ }
  obtain ⟨-, ⟨f₁, -⟩, d₁⟩ := hF LL O hO { V := W, ρ := ρ', cont := hρ' }
  haveI : Module.Finite LL ↥(DdR PD ρ') := f₁
  have key : ∀ b : ℤ, finrank LL ↥(FildR PD ρ' τ b) = finrank LL ↥(FildR PD ρ τ b) + if b ≤ 0 then 1 else 0 := by
    intro b
    obtain ⟨k₀, k₁, k₂⟩ := hS { V := V, ρ := ρ, cont := hρ, L := L₀ } { V := W, ρ := ρ', cont := hρ', L := L₁ }
      { V := LL, ρ := Representation.trivial LL G LL, cont := hT, L := L₂ } i p h.2.2.2.1 h.2.2.2.2 h.1 h.2.1
      h.2.2.1 (d₀ hV) (d₁ hW) (isDR_trivial PD) τ b
    haveI : Module.Finite LL ↥(FildR PD ρ' τ b) :=
      Submodule.finiteDimensional_of_le (S₂ := DdR PD ρ') (inf_le_left.trans inf_le_left)
    rw [← finrank_fildR_trivial PD τ b]
    exact finrank_add_of_exact _ _ _ _ _ k₀ k₁ k₂
  have h1 := hU τ hτ a
  unfold multV at h1 ⊢
  rw [key, key, Multiset.count_add, Multiset.count_singleton]
  push_cast
  split_ifs <;> omega
end GlobalTheory.CrysExt
