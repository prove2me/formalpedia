-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.formLatticeProps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:06:21.517771+00:00
-- url     : https://prove2.me/submissions/b16d9a1c-e24a-4613-bed8-86938f653109

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Mathlib
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Theorems.hex_81.hex_2a.Thm_GlobalTheory_HilbertThetaSeries_FormLat_symm_of_evenPos
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_HilbertThetaSeries_FormLat_bf_symm
import Theorems.hex_4e.hex_e6.Thm_GlobalTheory_HilbertThetaSeries_FormLat_bf_add_left
import Theorems.hex_04.hex_aa.Thm_GlobalTheory_HilbertThetaSeries_FormLat_bf_smul_left
import Theorems.hex_a5.hex_b9.Thm_GlobalTheory_HilbertThetaSeries_FormLat_bf_smul_right
import Theorems.hex_b6.hex_4b.Thm_GlobalTheory_HilbertThetaSeries_FormLat_qf_add
import Theorems.hex_93.hex_00.Thm_GlobalTheory_HilbertThetaSeries_FormLat_mem_LL
import Theorems.hex_d2.hex_fd.Thm_GlobalTheory_HilbertThetaSeries_FormLat_bf_int
import Theorems.hex_5c.hex_c6.Thm_GlobalTheory_HilbertThetaSeries_FormLat_trace_int
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_HilbertThetaSeries_FormLat_qf_int
import Theorems.hex_74.hex_cc.Thm_GlobalTheory_HilbertThetaSeries_FormLat_et_props
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ad.hex_6a.Thm_Formalism_FourierDecayAlt_P_A5x5_mem_LL
import Theorems.hex_e1.hex_84.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_qf_add
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_97.hex_45.Thm_GlobalTheory_LocalQuad_FiveVar_bf_add_left
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LocalQuad_FiveVar_bf_smul_left
import Theorems.hex_a5.hex_b0.Thm_GlobalTheory_LocalQuad_FiveVar_bf_smul_right
import Theorems.hex_a3.hex_88.Thm_GlobalTheory_LocalQuad_FiveVar_qf_add
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_TorusQuotientLift_Graded_mem_map
import Theorems.hex_03.hex_f7.Thm_GlobalTheory_WeilDown_qf_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f1.hex_4a.Thm_PI_LocDualGen_FpU_trace_int
import Theorems.hex_e4.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_DVR_qf_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory.HilbertThetaSeries.FormLat
namespace GlobalTheory.HilbertThetaSeries
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℤ), EvenPos G → (∀ x y : κ → F, BF G x y = BF G y x ∧ QF G (x + y) = QF G x + BF G x y + QF G y) ∧ (∀ (a : F) (x y : κ → F), BF G (a • x) y = a * BF G x y ∧ QF G (a • x) = a ^ 2 * QF G x ∧ QF G (-x) = QF G x) ∧ (∀ x y z : κ → F, BF G (x + y) z = BF G x z + BF G y z) ∧ (∀ x ∈ LL F κ, IsIntegral ℤ (QF G x) ∧ ∀ y ∈ LL F κ, IsIntegral ℤ (BF G x y)) ∧ (∀ x : κ → F, x ∈ LL F κ ↔ ∀ i, IsIntegral ℤ (x i)) ∧ (∀ (a : F) (x : κ → F), x ∈ aL κ a ↔ ∃ l ∈ LL F κ, x = a • l) ∧ (∀ x y : F, et (x + y) = et x * et y ∧ ‖et x‖ = 1 ∧ (et x = 1 ↔ ∃ n : ℤ, Algebra.trace ℚ F x = n) ∧ (IsIntegral ℤ x → et x = 1)) ∧ LL F κ ≤ dualL F G := by
  intro F _ _ κ _ _ G hG
  have hs : Gᵀ = G := symm_of_evenPos hG
  refine ⟨fun x y => ⟨bf_symm hs x y, qf_add hs x y⟩, fun a x y => ⟨bf_smul_left G a x y, ?_, ?_⟩,
    bf_add_left G, fun x hx => ⟨qf_int hG (mem_LL.mp hx), fun y hy => bf_int G (mem_LL.mp hx) (mem_LL.mp hy)⟩,
    fun x => mem_LL, fun a x => ?_, et_props, ?_⟩
  · unfold QF; rw [bf_smul_left, bf_smul_right]; ring
  · unfold QF BF; rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  · unfold aL
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
  · intro y hy l hl
    exact trace_int (bf_int G (mem_LL.mp hy) (mem_LL.mp hl))
end GlobalTheory.HilbertThetaSeries
