-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.curv_finset_sum_of_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:06.721671+00:00
-- url     : https://prove2.me/submissions/07f5626e-0485-4ec2-bcac-e265ff0ad32a

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvFinsetSumOfDiff
import Theorems.hex_5e.hex_f6.Thm_GlobalTheory_TorsionForm_OneVec_superconn_finset_sum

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (b : E) (u : ℝ) {ι : Type} (s : Finset ι) (G : ι → (Fin g → ℂ) → Ext (n + n + g))
    (hG : ∀ i, Differentiable ℝ (G i)) (z : Fin g → ℂ)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (superconn τ h β u fun P : Pt E g => G i P.2) (b, z)) :
    curv τ h β b u (fun y => ∑ i ∈ s, G i y) z = ∑ i ∈ s, curv τ h β b u (G i) z := by
  have inner : (superconn τ h β u fun P : Pt E g => ∑ i ∈ s, G i P.2) =
      fun P => ∑ i ∈ s, superconn τ h β u (fun P : Pt E g => G i P.2) P := by
    funext P
    exact superconn_finset_sum τ h β u s (fun i (P : Pt E g) => G i P.2) P
      fun i _ => ((hG i) P.2).comp P differentiableAt_snd
  simp only [curv]
  rw [inner]
  exact superconn_finset_sum τ h β u s _ (b, z) hd
end GlobalTheory.TorsionForm.OneVec
