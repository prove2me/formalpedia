-- Prove2me | solution 1 for GlobalTheory.Mean4.elim_ofGG_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:27.981136+00:00
-- url     : https://prove2.me/submissions/3a0c0f5d-f26d-48bc-b3b2-95a4511c7502

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_df.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution (D : D7) (a b : ℝ) (τ : D.what₂.Tau) (g : D.R.GG) :
    (ofGG D (toGG D (Sum.inl τ) * g)).elim (fun _ => a) (fun _ => b) =
      (ofGG D g).elim (fun _ => a) (fun _ => b) := by
  have hτ : toGG D (Sum.inl τ) ∈ D.R.Psi := (D.eTau τ).2
  have h1 : toGG D (Sum.inl τ) * g ∈ D.R.Psi ↔ g ∈ D.R.Psi :=
    Subgroup.mul_mem_cancel_left _ hτ
  have h2 : toGG D (Sum.inl τ) * g * D.R.cc ∈ D.R.Psi ↔
      g * D.R.cc ∈ D.R.Psi := by
    rw [mul_assoc]; exact Subgroup.mul_mem_cancel_left _ hτ
  unfold ofGG
  by_cases hg : g ∈ D.R.Psi
  · rw [dif_pos hg, dif_pos (h1.2 hg)]; rfl
  · rw [dif_neg hg, dif_neg (fun h => hg (h1.1 h))]
    by_cases hc : g * D.R.cc ∈ D.R.Psi
    · rw [dif_pos hc, dif_pos (h2.2 hc)]; rfl
    · rw [dif_neg hc, dif_neg (fun h => hc (h2.1 h))]
end GlobalTheory.Mean4
