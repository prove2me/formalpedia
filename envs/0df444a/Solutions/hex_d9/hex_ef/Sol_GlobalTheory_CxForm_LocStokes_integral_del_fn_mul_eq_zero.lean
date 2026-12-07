-- Prove2me | solution 1 for GlobalTheory.CxForm.LocStokes.integral_del_fn_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:45:46.048868+00:00
-- url     : https://prove2.me/submissions/63fd2566-4948-4826-b31b-da0e40c57dd8

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelFnMulEqZeroOfIsForm
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelStatement
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_8e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZero
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_CxForm_FormMul_isForm_mul
import Theorems.hex_89.hex_1c.Thm_GlobalTheory_CxForm_HolAtlas_isForm_fn
import Theorems.hex_70.hex_aa.Thm_GlobalTheory_CxForm_LocStokes_integral_del_fn_mul_eq_zero_of_isForm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_3f.hex_7e.Thm_GlobalTheory_T_holAtlas_isForm_del


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.LocStokes
namespace GlobalTheory.CxForm.LocStokes
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (γ : A.Fld) (χ : M → ℝ) (i : A.ι), A.IsForm γ → A.SmoothOn univ (fun y => (χ y : ℂ)) → tsupport χ ⊆ (A.e i).source → A.integral (A.del (A.fn χ * γ)) = 0 := by
  intro M _ _ _ _ _ _ n A γ χ i hγ hχ hs
  exact integral_del_fn_mul_eq_zero_of_isForm A γ χ i hγ hχ hs
    (GlobalTheory.T.holAtlas_isForm_del A _ (FormMul.isForm_mul A _ _ (A.isForm_fn hχ) hγ))
end GlobalTheory.CxForm.LocStokes
