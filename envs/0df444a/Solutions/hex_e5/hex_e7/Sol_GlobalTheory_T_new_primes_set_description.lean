-- Prove2me | solution 1 for GlobalTheory.T.new_primes_set_description
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:06:27.651375+00:00
-- url     : https://prove2.me/submissions/b6191de6-81c4-4575-b44d-3faee2dd8afa

import Mathlib
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescriptionStatement
import Theorems.hex_f9.hex_e9.Thm_GlobalTheory_Mean4_setB_newP_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ B₀ B : ℝ, 0 ≤ B₀ → (B₀ ≤ B → setB Y B₀ ⊆ setB Y B) ∧ (∀ p ∈ setB Y B, p.Prime) ∧ (∀ p : ℕ, p ∈ newPrimes Y B₀ B ↔ p.Prime ∧ B₀ < p ∧ p ≤ ⌊B⌋₊ ∧ ¬ p ∣ 2 * dE D ∧ p ∉ Y.lev) ∧ ∀ n : ℕ, newPrimes Y B₀ n = (Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧ B₀ < (p : ℝ) ∧ ¬ p ∣ 2 * dE D ∧ p ∉ Y.lev) := by
  first | exact @GlobalTheory.Mean4.setB_newP_facts | exact GlobalTheory.Mean4.setB_newP_facts | (intros; apply GlobalTheory.Mean4.setB_newP_facts <;> assumption)
end _root_.GlobalTheory.T
