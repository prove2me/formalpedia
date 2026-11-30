-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.rhobar_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:02:08.585581+00:00
-- url     : https://prove2.me/submissions/2a19e773-da77-43ef-b7ee-4cf98b70aae1

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_8c.hex_c8.Thm_Formalism_MainNotions_SumRepresentations_placesOver_finite
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (hC : Cheb N) (hr : GoodR N i r)
    (rb : G H.E N.Om →* GL (Fin R.r) (IsLocalRing.ResidueField (N.O i))) (hrb : IsRhoBar N i rb)
    (x : N.X i) (g : G H.E N.Om) :
    ((rb g : GL _ _) : Matrix (Fin R.r) (Fin R.r) _).charpoly *
      ∏ c ∈ Finset.Icc 1 R.t, (X - C (IsLocalRing.residue (N.O i) ((N.chi i c g : (N.O i)ˣ) : N.O i))) =
    ((redRep N i (r x) g : GL _ _) :
      Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))).charpoly := by
  have hfin : (placesOver H.E (N.l i) ∪ ↑(N.S i) ∪ ↑(N.Q i) : Set (PlE H)).Finite :=
    ((placesOver_finite H.E (N.l i) (N.lPrime i).out.ne_zero).union (N.S i).finite_toSet).union
      (N.Q i).finite_toSet
  have hD := dense_iff_closure_eq.2 (hC _ hfin)
  have hm : IsOpen ((IsLocalRing.maximalIdeal (N.O i) : Ideal (N.O i)) : Set (N.O i)) := by
    have := (isAdic_iff.1 (N.O_adic i)).1 1
    rwa [pow_one] at this
  have o1 : IsOpen {h : G H.E N.Om | g⁻¹ * h ∈ rb.ker} :=
    hrb.1.preimage (continuous_const.mul continuous_id)
  have o2 : IsOpen {h : G H.E N.Om | ∀ a b, ((r x h : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) a b -
      ((r x g : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) a b ∈ IsLocalRing.maximalIdeal (N.O i)} := by
    have e : {h : G H.E N.Om | ∀ a b, ((r x h : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) a b -
        ((r x g : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) a b ∈ IsLocalRing.maximalIdeal (N.O i)} =
        ⋂ a, ⋂ b, (fun h : G H.E N.Om => ((r x h : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) a b -
          ((r x g : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) a b) ⁻¹'
          ((IsLocalRing.maximalIdeal (N.O i) : Ideal (N.O i)) : Set (N.O i)) := by
      ext h
      simp
    rw [e]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => hm.preimage ?_
    exact (((continuous_apply b).comp ((continuous_apply a).comp (hr x).1))).sub continuous_const
  have o3 : IsOpen {h : G H.E N.Om | ∀ c ∈ Finset.Icc 1 R.t, ((N.chi i c h : (N.O i)ˣ) : N.O i) -
      ((N.chi i c g : (N.O i)ˣ) : N.O i) ∈ IsLocalRing.maximalIdeal (N.O i)} := by
    have e : {h : G H.E N.Om | ∀ c ∈ Finset.Icc 1 R.t, ((N.chi i c h : (N.O i)ˣ) : N.O i) -
        ((N.chi i c g : (N.O i)ˣ) : N.O i) ∈ IsLocalRing.maximalIdeal (N.O i)} =
        ⋂ c ∈ Finset.Icc 1 R.t, (fun h : G H.E N.Om => ((N.chi i c h : (N.O i)ˣ) : N.O i) -
          ((N.chi i c g : (N.O i)ˣ) : N.O i)) ⁻¹'
          ((IsLocalRing.maximalIdeal (N.O i) : Ideal (N.O i)) : Set (N.O i)) := by
      ext h
      simp
    rw [e]
    exact isOpen_biInter_finset fun c _ => hm.preimage ((N.chi_cont i c).sub continuous_const)
  obtain ⟨σ, ⟨⟨h1, h2⟩, h3⟩, ⟨w, hw, hsp, B, hB, hF⟩⟩ := hD.inter_open_nonempty _ ((o1.inter o2).inter o3)
    ⟨g, ⟨by simp, by simp⟩, by simp⟩
  simp only [Set.mem_union, not_or, Finset.mem_coe] at hw
  have hres : ∀ a b : N.O i, a - b ∈ IsLocalRing.maximalIdeal (N.O i) →
      IsLocalRing.residue (N.O i) a = IsLocalRing.residue (N.O i) b := fun a b h => Ideal.Quotient.eq.2 h
  have e1 : rb σ = rb g := by
    have : rb (g⁻¹ * σ) = 1 := h1
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  have e2 : ((redRep N i (r x) σ : GL _ _) :
      Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))) =
      ((redRep N i (r x) g : GL _ _) :
        Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))) := by
    ext a b
    exact hres _ _ (h2 a b)
  have e3 : ∏ c ∈ Finset.Icc 1 R.t, (X - C (IsLocalRing.residue (N.O i) ((N.chi i c σ : (N.O i)ˣ) : N.O i))) =
      ∏ c ∈ Finset.Icc 1 R.t, (X - C (IsLocalRing.residue (N.O i) ((N.chi i c g : (N.O i)ˣ) : N.O i))) :=
    Finset.prod_congr rfl fun c hc => by rw [hres _ _ (h3 c hc)]
  have hso : SplitOut N i w := ⟨hsp, hw.1.1, hw.1.2, hw.2⟩
  have k1 := hrb.2 x w hso B σ hB hF
  have k2 := (hr x).2.2 w hso B σ hB hF
  rw [← e1, ← e2, ← e3, k1, ← k2, ← Matrix.charpoly_map]
  rfl
end Formalism.MainNotions.SumRepresentations
