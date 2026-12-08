-- Prove2me | solution 1 for GlobalTheory.FinPl.KSplit.inK_iff_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:08:33.001673+00:00
-- url     : https://prove2.me/submissions/4a2717b6-4919-4509-9462-f41a0ed588e7

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_28.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlacesIffPlaceSetProd
import Theorems.hex_c4.hex_8d.Thm_GlobalTheory_FinPl_KSplit_idAt_mono
import Theorems.hex_91.hex_2e.Thm_GlobalTheory_FinPl_KSplit_mul_mem_idAt
import Theorems.hex_88.hex_53.Thm_GlobalTheory_FinPl_KSplit_eQ_off
import Theorems.hex_d5.hex_13.Thm_GlobalTheory_FinPl_KSplit_one_sub_eQ_off
import Theorems.hex_6d.hex_e1.Thm_GlobalTheory_FinPl_KSplit_eQ_mul_of_in
import Theorems.hex_3b.hex_59.Thm_GlobalTheory_FinPl_KSplit_eQ_mul_of_out
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_FinPl_KSplit_mem_latV_iff_parts
import Theorems.hex_47.hex_f5.Thm_GlobalTheory_FinPl_KSplit_mt_mul
import Theorems.hex_5c.hex_8f.Thm_GlobalTheory_FinPl_KSplit_mt_inj
import Theorems.hex_4a.hex_8a.Thm_GlobalTheory_FinPl_KSplit_mulVec_mem
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_FinPl_KSplit_cut_mul_cut
import Theorems.hex_eb.hex_b5.Thm_GlobalTheory_FinPl_KSplit_prod_parts
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_FinPl_KSplit_inK_cut
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_bc.hex_58.Thm_GlobalTheory_FinPl_SetCut_idemQ_mul_self
import Theorems.hex_f9.hex_2f.Thm_GlobalTheory_FinPl_SetCut_mem_congGrp_iff
import Theorems.hex_e2.hex_77.Thm_GlobalTheory_FinPl_SetCut_mt_cutG
import Theorems.hex_9a.hex_e0.Thm_GlobalTheory_FinPl_SetCut_one_sub_idemQ_mul_self
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.KSplit
open GlobalTheory.FinPl.SetCut
variable {D : D7}
namespace GlobalTheory.FinPl.KSplit
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (L : Lat V) (P : Pl D → Prop) (Q : Finset (Pl D)) (κ : GA D V),
    InK V L P κ ↔ ∃ a b, InK V L (fun p => P p ∧ p ∈ Q) a ∧ InK V L (fun p => P p ∧ p ∉ Q) b ∧ κ = a * b := by
  intro D V L P Q κ
  have e1 : algebraMap (AF D.host.F) (AE D) (1 - idemQ D Q) = 1 - eQ Q := by rw [map_sub, map_one]
  constructor
  · intro hκ
    refine ⟨cutG V _ (idemQ_mul_self Q) κ, cutG V _ (one_sub_idemQ_mul_self Q) κ,
      inK_cut V L _ _ (eQ_off Q) (fun a ha => eQ_mul_of_in Q ha)
        (fun y hy h => ((mem_latV_iff_parts V L P Q hy).1 h).1) hκ,
      inK_cut V L _ _ (by rw [e1]; exact one_sub_eQ_off Q)
        (fun a ha => by rw [e1, sub_mul, eQ_mul_of_out Q ha, one_mul, sub_zero])
        (fun y hy h => by rw [e1]; exact ((mem_latV_iff_parts V L P Q hy).1 h).2) hκ, mt_inj V ?_⟩
    rw [mt_mul, mt_cutG, mt_cutG, e1]
    exact (cut_mul_cut _ (by rw [← map_mul, idemQ_mul_self]) _).symm
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hA := (mem_congGrp_iff V _ _).1 ha.1
    have hB := (mem_congGrp_iff V _ _).1 hb.1
    refine ⟨mul_mem ((mem_congGrp_iff V _ _).2 fun i j => idAt_mono (fun _ h => h.1) (hA i j))
      ((mem_congGrp_iff V _ _).2 fun i j => idAt_mono (fun _ h => h.1) (hB i j)), fun y hy => ?_⟩
    have hp := prod_parts (eQ Q) (mt V a) (mt V b) (Matrix.ext fun i j => eQ_mul_of_in Q (hA i j))
      (Matrix.ext fun i j => eQ_mul_of_out Q (hB i j)) y
    rw [mem_latV_iff_parts V L P Q hy, mem_latV_iff_parts V L P Q (mulVec_mem V _ hy), mt_mul, hp.1, hp.2]
    exact and_congr (ha.2 _ fun i => mul_mem_idAt (eQ_off Q) (hy i))
      (hb.2 _ fun i => mul_mem_idAt (one_sub_eQ_off Q) (hy i))
end GlobalTheory.FinPl.KSplit
