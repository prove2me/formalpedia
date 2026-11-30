-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.curv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:57:31.785957+00:00
-- url     : https://prove2.me/submissions/5d7196b3-cbff-44db-a87d-50e0b1a1c466

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvFinsetSumOfDiff
import Definitions.hex_f8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiableStatement
import Definitions.hex_42.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSections
import Theorems.hex_cd.hex_45.Thm_GlobalTheory_T_superconnection_differentiable
import Theorems.hex_cc.hex_3d.Thm_GlobalTheory_TorsionForm_OneVec_curv_finset_sum_of_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g m : ℕ}
    {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ}
    {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin m → E) {b : E}, b ∈ B → ∀ {ι : Type} (s : Finset ι)
    (G : ι → (Fin g → ℂ) → Ext (m + m + g)), (∀ i, ContDiff ℝ ∞ (G i)) → ∀ (u : ℝ) (z : Fin g → ℂ),
    curv τ h β b u (fun y => ∑ i ∈ s, G i y) z = ∑ i ∈ s, curv τ h β b u (G i) z := by
  intro E _ _ _ g m B τ M j h hD β b hb ι s G hG u z
  exact curv_finset_sum_of_diff τ h β b u s G (fun i => (hG i).differentiable (by simp)) z
    fun i _ => GlobalTheory.T.superconnection_differentiable hD β hb (G i) (hG i) u z
end GlobalTheory.TorsionForm.OneVec
