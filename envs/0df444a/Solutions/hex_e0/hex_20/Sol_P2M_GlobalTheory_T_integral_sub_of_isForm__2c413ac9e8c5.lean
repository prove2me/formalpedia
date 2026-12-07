-- Prove2me | solution 1 for P2M_GlobalTheory_T_integral_sub_of_isForm__2c413ac9e8c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:37:54.052057+00:00
-- url     : https://prove2.me/submissions/62505158-9eb1-435a-b050-5640d348a666

import Mathlib
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
import Theorems.hex_ee.hex_39.Thm_GlobalTheory_CxForm_HolAtlas_integral_sub_of_isForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α β : A.Fld), A.IsForm α → A.IsForm β →
    A.integral (α - β) = A.integral α - A.integral β := by
  first | exact @GlobalTheory.CxForm.HolAtlas.integral_sub_of_isForm | exact GlobalTheory.CxForm.HolAtlas.integral_sub_of_isForm | (intros; apply GlobalTheory.CxForm.HolAtlas.integral_sub_of_isForm <;> assumption)
end _root_.GlobalTheory.T
