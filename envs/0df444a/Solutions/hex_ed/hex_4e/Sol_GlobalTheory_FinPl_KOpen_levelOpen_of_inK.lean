-- Prove2me | solution 1 for GlobalTheory.FinPl.KOpen.levelOpen_of_inK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:37:46.87808+00:00
-- url     : https://prove2.me/submissions/293b93ab-bdb1-40c1-8b08-b74014d9b587

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Theorems.hex_68.hex_e0.Thm_GlobalTheory_FinPl_KOpen_indicatorAdele_integral
import Theorems.hex_39.hex_fa.Thm_GlobalTheory_FinPl_KOpen_one_sub_indP_int
import Theorems.hex_e1.hex_00.Thm_GlobalTheory_FinPl_KOpen_compFin_e
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_FinPl_KOpen_e_mul_of_supp
import Theorems.hex_76.hex_01.Thm_GlobalTheory_FinPl_KOpen_e_mul_fin
import Theorems.hex_70.hex_c7.Thm_GlobalTheory_FinPl_KOpen_mem_idAt_of_fin
import Theorems.hex_53.hex_69.Thm_GlobalTheory_FinPl_KOpen_mem_latV_iff
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_FinPl_KOpen_supp_mulVec
import Theorems.hex_22.hex_4c.Thm_GlobalTheory_FinPl_KOpen_fin_mulVec
import Theorems.hex_85.hex_ed.Thm_GlobalTheory_FinPl_KOpen_keeps_of_core
import Theorems.hex_57.hex_c8.Thm_GlobalTheory_FinPl_KOpen_fin_sub_one
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_AdelicU_mem_levelOpen_iff_latHat
import Theorems.hex_f9.hex_2f.Thm_GlobalTheory_FinPl_SetCut_mem_congGrp_iff
import Theorems.hex_13.hex_0c.Thm_GlobalTheory_KStabBridge_e_mul_of_supp
import Theorems.hex_fe.hex_1d.Thm_GlobalTheory_KStabBridge_exists_fin_lift
import Theorems.hex_8f.hex_cd.Thm_GlobalTheory_KStabBridge_keeps_of_core
import Theorems.hex_e3.hex_0d.Thm_GlobalTheory_KStabBridge_latHat_smul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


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
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.KOpen
variable {D : D7}
namespace GlobalTheory.FinPl.KOpen
theorem _root_.solution (S : HSp D) (L : Lat S) (hL : L.FG) (P : Pl D → Prop) {g : GA D S}
    (hg : InK S L P g) : g ∈ GlobalTheory.AdelicU.levelOpen D.sp.cm.sig S.gram L := by
  refine (GlobalTheory.AdelicU.mem_levelOpen_iff_latHat _ _ hL g).2 ?_
  have hI := (SetCut.mem_congGrp_iff S _ g).1 hg.1
  refine keeps_of_core (latHat D.host.F D.host.E (L : Set (Fin S.rank → D.host.E)))
    (indP D P ⊗ₜ[D.host.F] (1 : D.host.E))
    (e_mul_of_supp P _ fun w hw => by rw [compFin_e, if_neg hw])
    (fun z hz => GlobalTheory.KStabBridge.latHat_smul _ (indicatorAdele_integral P) hz) (fun z hz => ?_) _ (fun i j => ?_) (fun z => ?_)
  · have := GlobalTheory.KStabBridge.latHat_smul _ (one_sub_indP_int P) hz
    rwa [TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def] at this
  · rw [← fin_sub_one]; exact e_mul_fin (hI i j)
  · choose lift hl1 hl2 using GlobalTheory.KStabBridge.exists_fin_lift (D := D)
    let y : Fin S.rank → AE D := fun i => lift ((indP D P ⊗ₜ[D.host.F] (1 : D.host.E)) * z i)
    have hy : ∀ i, y i ∈ idAt D P := fun i => mem_idAt_of_fin P (hl1 _) (hl2 _)
    have hfy : finPart D ∘ y = (indP D P ⊗ₜ[D.host.F] (1 : D.host.E)) • z := funext fun i => hl2 _
    have h := hg.2 y hy
    rw [mem_latV_iff S L P y hy, mem_latV_iff S L P _ (supp_mulVec S P g hy), fin_mulVec, hfy] at h
    exact h
end GlobalTheory.FinPl.KOpen
