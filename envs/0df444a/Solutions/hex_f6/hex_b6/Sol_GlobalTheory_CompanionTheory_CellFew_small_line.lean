-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellFew.small_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:02:19.581561+00:00
-- url     : https://prove2.me/submissions/c9e3f0f2-cfa3-4c7d-bb7d-b1aead27e064

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.CellFew
theorem _root_.solution (nb : hermA D p → G D p) (w : G D p) (e : AE D) (he2 : e * e = e) (hce : cA D e = e)
    (hcont0 : Continuous (fun y : hermS D p e => nb y.1)) (hnb0 : nb (0 : hermS D p e).1 = 1)
    (hsm : ∀ V ∈ 𝓝 (0 : AE D), ∀ M : ℕ, ∃ t : Fin M → ℚ, Function.Injective t ∧ ∀ j, incA D (t j : D.host.E) * e ∈ V)
    (Y : Mx D p p) (hY : adj Y = Y) (V : Set (G D p)) (hV : V ∈ 𝓝 (1 : G D p)) (M : ℕ) :
    ∃ t : Fin M → ℚ, Function.Injective t ∧
      ∀ j, w * nb (lineS e he2 hce Y hY (incA D (t j : D.host.E)) (cA_incA_rat _)).1 * w⁻¹ ∈ V := by
  have hcont : Continuous (fun z : hermS D p e => w * nb z.1 * w⁻¹) :=
    (continuous_const.mul hcont0).mul continuous_const
  have hV0 : (fun z : hermS D p e => w * nb z.1 * w⁻¹) ⁻¹' V ∈ 𝓝 (0 : hermS D p e) := by
    apply hcont.continuousAt.preimage_mem_nhds
    show V ∈ 𝓝 (w * nb (0 : hermS D p e).1 * w⁻¹)
    rw [hnb0, mul_one, mul_inv_cancel]
    exact hV
  have hind : Topology.IsInducing (fun z : hermS D p e => (z.1.1 : Mx D p p)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hV0
  obtain ⟨W', hW', hsub⟩ := hV0
  have hV' : (fun a : AE D => a • Y) ⁻¹' W' ∈ 𝓝 (0 : AE D) := by
    have hc : Continuous (fun a : AE D => a • Y) := continuous_id.smul continuous_const
    apply hc.continuousAt.preimage_mem_nhds
    show W' ∈ 𝓝 ((0 : AE D) • Y)
    rw [zero_smul]
    exact hW'
  obtain ⟨t, ht, htV⟩ := hsm _ hV' M
  exact ⟨t, ht, fun j => hsub (a := lineS e he2 hce Y hY _ (cA_incA_rat _)) (htV j)⟩
end GlobalTheory.CompanionTheory.CellFew
