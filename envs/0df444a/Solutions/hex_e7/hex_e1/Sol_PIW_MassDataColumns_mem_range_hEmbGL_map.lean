-- Prove2me | solution 1 for PIW.MassDataColumns.mem_range_hEmbGL_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:09.962391+00:00
-- url     : https://prove2.me/submissions/95048305-986d-49cd-95da-f8d6bf22f2b4

import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
import Definitions.hex_21.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
import Definitions.hex_9d.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCountStepOfModels
import Definitions.hex_a9.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfFrameBasis
import Definitions.hex_b5.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfAdapted
import Definitions.hex_c6.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffSG
import Definitions.hex_5d.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdapt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_83.Thm_MassDataIdxStIm_hEmb_inj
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


section
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
section Pos
variable {E : Type} [Field E] {n r k : ℕ}
end Pos
section Red
variable {O K : Type} [CommRing O] [CommRing K] {r k : ℕ}
private theorem coe_glRed {ι' R S : Type} [Fintype ι'] [DecidableEq ι'] [CommRing R] [CommRing S]
    (π : R →+* S) (M : GL ι' R) :
    ((MassDataIdxRed.glRed π M : GL ι' S) : Matrix ι' ι' S) = (M : Matrix ι' ι' R).map π := rfl
private theorem coe_hEmbGL {A : Type} [CommRing A] (g : GL (Fin k) A) :
    ((hEmbGL (A := A) r k g : GL (Idx r k) A) : Matrix (Idx r k) (Idx r k) A) =
      hEmb r (g : Matrix (Fin k) (Fin k) A) := rfl
private theorem hEmb_map' {A B : Type} [CommRing A] [CommRing B] (π : A →+* B)
    (h : Matrix (Fin k) (Fin k) A) : (hEmb r h).map π = hEmb r (h.map π) := by
  unfold hEmb midEmb
  simp [Matrix.fromBlocks_map]
private theorem hEmb_wI_wI {A : Type} [CommRing A] (h : Matrix (Fin k) (Fin k) A) (i j : Fin k) :
    hEmb r h (wI i) (wI j) = h i j := by
  unfold hEmb midEmb
  simp
end Red
variable {D : D7}
end PIW.MassDataColumns
end
end

set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {O K : Type} [CommRing O] [CommRing K] {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (ι : O →+* K) (hι : Function.Injective ι) (M : GL (Idx r k) O) :
    M ∈ (hEmbGL (A := O) r k).range ↔ MassDataIdxRed.glRed ι M ∈ (hEmbGL (A := K) r k).range := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨MassDataIdxRed.glRed ι g, Units.ext (by simp only [coe_glRed, coe_hEmbGL, hEmb_map'])⟩
  · rintro ⟨g, hg⟩
    have key : ∀ N : GL (Idx r k) O,
        (∃ g' : GL (Fin k) K, hEmbGL (A := K) r k g' = MassDataIdxRed.glRed ι N) →
        hEmb r (Matrix.of fun i j => (N : Matrix (Idx r k) (Idx r k) O) (wI i) (wI j)) =
          (N : Matrix (Idx r k) (Idx r k) O) := by
      rintro N ⟨g', hg'⟩
      have hN : (N : Matrix (Idx r k) (Idx r k) O).map ι = hEmb r (g' : Matrix (Fin k) (Fin k) K) := by
        rw [← coe_glRed, ← hg', coe_hEmbGL]
      have hb : (Matrix.of fun i j => (N : Matrix (Idx r k) (Idx r k) O) (wI i) (wI j)).map ι =
          (g' : Matrix (Fin k) (Fin k) K) := by
        ext i j
        have h := congrFun (congrFun hN (wI i)) (wI j)
        rw [Matrix.map_apply, hEmb_wI_wI] at h
        simp only [Matrix.map_apply, Matrix.of_apply]
        exact h
      ext s t
      apply hι
      have h1 := congrFun (congrFun (hEmb_map' (r := r) ι
        (Matrix.of fun i j => (N : Matrix (Idx r k) (Idx r k) O) (wI i) (wI j))) s) t
      rw [Matrix.map_apply, hb] at h1
      have h2 := congrFun (congrFun hN s) t
      rw [Matrix.map_apply] at h2
      rw [h1, h2]
    have hM := key M ⟨g, hg⟩
    have hMi := key M⁻¹ ⟨g⁻¹, by rw [map_inv, map_inv, hg]⟩
    refine ⟨⟨Matrix.of fun i j => (M : Matrix (Idx r k) (Idx r k) O) (wI i) (wI j),
      Matrix.of fun i j => ((M⁻¹ : GL (Idx r k) O) : Matrix (Idx r k) (Idx r k) O) (wI i) (wI j), ?_, ?_⟩, ?_⟩
    · apply MassDataIdxStIm.hEmb_inj (r := r)
      rw [← MassDataIdxStIm.hEmb_mul, hM, hMi, Units.mul_inv, MassDataIdxStIm.hEmb_one]
    · apply MassDataIdxStIm.hEmb_inj (r := r)
      rw [← MassDataIdxStIm.hEmb_mul, hM, hMi, Units.inv_mul, MassDataIdxStIm.hEmb_one]
    · exact Units.ext (by rw [coe_hEmbGL]; exact hM)
end PIW.MassDataColumns
