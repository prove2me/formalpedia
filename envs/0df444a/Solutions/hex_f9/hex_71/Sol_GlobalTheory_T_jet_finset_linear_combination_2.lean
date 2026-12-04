-- Prove2me | solution 2 for GlobalTheory.T.jet_finset_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:44:32.96239+00:00
-- url     : https://prove2.me/submissions/7770a5d3-4c22-437d-8a1c-5a880f12e7ff

import Mathlib
import Definitions.hex_d1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFinsetLinearCombination
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFinsetLinearCombinationStatement
import Theorems.hex_b7.hex_5d.Thm_GlobalTheory_ColNorms_jetC_sum_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (a b : ℕ) (cD : ι → ℂ) (α : Type) (R : Finset α) (c : α → ℂ) (F : α → VCx ι a b → ℂ), (∀ x ∈ R, Differentiable ℂ (F x)) → ∀ m, jetC cD (fun z => ∑ x ∈ R, c x * F x z) m = ∑ x ∈ R, c x * jetC cD (F x) m := by
  first | exact @GlobalTheory.ColNorms.jetC_sum_mul | exact GlobalTheory.ColNorms.jetC_sum_mul | (intros; apply GlobalTheory.ColNorms.jetC_sum_mul <;> assumption)
end _root_.GlobalTheory.T
