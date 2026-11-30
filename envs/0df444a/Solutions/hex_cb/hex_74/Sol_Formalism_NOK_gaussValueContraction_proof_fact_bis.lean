-- Prove2me | solution 1 for Formalism.NOK.gaussValueContraction_proof_fact_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:46:48.424757+00:00
-- url     : https://prove2.me/submissions/d903f832-62cf-449d-b20e-1ddbbcbe87a9

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Theorems.hex_d8.hex_e4.Thm_Formalism_NOK_gapLagrange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open Polynomial
namespace Formalism.NOK
theorem _root_.solution : GapPure1 := by
  intro ℓ _ V _ _ T c hc a S η b E R₁ R₂ x hb hR₁ hR₂ h1 h2 hE
  have m1 : ∀ r ∈ R₁, (b : ℤ) - S - a + 1 ≤ r ∧ r ≤ b := fun r hr => Finset.mem_Icc.1 (hR₁ hr)
  have m2 : ∀ r ∈ R₂, ((b : ℤ) + 1 ≤ r ∧ r ≤ b + S + a) ∨ (1 - (η : ℤ) ≤ r ∧ r ≤ η + a) := by
    intro r hr
    simpa only [Finset.mem_union, Finset.mem_Icc] using hR₂ hr
  have hall : ∀ r ∈ R₁ ∪ R₂, 1 - (η : ℤ) ≤ r ∧ r ≤ b + S + a := by
    intro r hr
    rcases Finset.mem_union.1 hr with hr | hr
    · have := m1 r hr
      omega
    · have := m2 r hr
      omega
  refine gapLagrange ℓ V T c hc R₁ R₂ x 2 ![(b : ℤ) - S - a + 1, 1 - η] ![2 * S + 2 * a, 2 * η + a]
    (b + S + a + η) E ?_ h1 h2 ?_ ?_ ?_
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    have := m1 r hr1
    have := m2 r hr2
    omega
  · intro r hr
    rcases Finset.mem_union.1 hr with hr | hr
    · have := m1 r hr
      refine ⟨0, ?_⟩
      simp only [Matrix.cons_val_zero]
      push_cast
      omega
    · rcases m2 r hr with h | h
      · refine ⟨0, ?_⟩
        simp only [Matrix.cons_val_zero]
        push_cast
        omega
      · refine ⟨1, ?_⟩
        simp only [Matrix.cons_val_one]
        push_cast
        omega
  · intro r hr r' hr'
    have := hall r hr
    have := hall r' hr'
    rw [abs_le]
    push_cast
    constructor <;> omega
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    convert hE using 1
    push_cast
    ring
end Formalism.NOK
