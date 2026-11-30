-- Prove2me | solution 1 for Formalism.NOK.gaussValueContraction_proof_fact_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:35:03.574504+00:00
-- url     : https://prove2.me/submissions/4a5d3523-2687-43d6-8cc2-066fc81c492a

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
theorem _root_.solution : GapPure2 := by
  intro ℓ _ V _ _ T c hc a S b E R₁ x hab hR₁ h1 h2 hE
  have m1 : ∀ r ∈ R₁, (1 ≤ r ∧ r ≤ (a : ℤ)) ∨ (-(b : ℤ) - S + 1 ≤ r ∧ r ≤ -(b : ℤ) + a) := by
    intro r hr
    simpa only [Finset.mem_union, Finset.mem_Icc] using hR₁ hr
  have h1' : aeval T (∏ j ∈ ({0} : Finset ℤ), (X - C (c j))) x = 0 := by
    rw [Finset.prod_singleton]
    exact h1
  have hall : ∀ r ∈ ({0} : Finset ℤ) ∪ R₁, -(b : ℤ) - S + 1 ≤ r ∧ r ≤ a := by
    intro r hr
    rcases Finset.mem_union.1 hr with hr | hr
    · rw [Finset.mem_singleton] at hr
      omega
    · have := m1 r hr
      omega
  refine gapLagrange ℓ V T c hc {0} R₁ x 2 ![0, -(b : ℤ) - S + 1] ![a + 1, S + a]
    (b + S + a) E ?_ h1' h2 ?_ ?_ ?_
  · rw [Finset.disjoint_singleton_left]
    intro h0
    have := m1 0 h0
    omega
  · intro r hr
    rcases Finset.mem_union.1 hr with hr | hr
    · rw [Finset.mem_singleton] at hr
      refine ⟨0, ?_⟩
      simp only [Matrix.cons_val_zero]
      push_cast
      omega
    · rcases m1 r hr with h | h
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
