-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.ddc_comp_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:11.794635+00:00
-- url     : https://prove2.me/submissions/a730f6e1-b21c-485f-a8d0-bff93dd77163

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_SqIsoIsom_mulL_apply
import Theorems.hex_10.hex_99.Thm_GlobalTheory_SqIsoIsom_mulN_eq
import Theorems.hex_cc.hex_cb.Thm_GlobalTheory_SqIsoIsom_ddc_comp_clm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SqIsoIsom
theorem _root_.solution {s : Set (Pt E g)} {u : Pt E g → ℝ} (n : ℤ) (hs : IsOpen s)
    (hmap : Set.MapsTo (mulN n) s s) (hu : ContDiffOn ℝ 2 u s) :
    ∀ P ∈ s, ∀ v w : Pt E g, ddc (fun Q => u (mulN n Q)) P v w =
      ddc u (mulN n P) (mulN n v) (mulN n w) := by
  rw [mulN_eq] at hmap ⊢
  refine ddc_comp_clm (mulL n) (fun x => ?_) hs hmap hu
  rw [mulL_apply, mulL_apply]
  exact Prod.ext rfl (smul_comm _ _ _)
end GlobalTheory.SqIsoIsom
