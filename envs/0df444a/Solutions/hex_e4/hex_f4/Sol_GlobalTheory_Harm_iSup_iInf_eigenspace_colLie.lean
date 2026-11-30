-- Prove2me | solution 1 for GlobalTheory.Harm.iSup_iInf_eigenspace_colLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:30:24.797273+00:00
-- url     : https://prove2.me/submissions/b51f0009-4584-4c63-8341-b21f4377669c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_76.hex_8d.Thm_GlobalTheory_Harm_colLie_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
variable (R T p q κ)
namespace GlobalTheory.Harm
theorem _root_.solution :
    ⨆ μ : T → κ → ℤ, (⨅ t, ⨅ k, Module.End.eigenspace (colLie R p q t k k) (μ t k : R)) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem (colWeight m) ?_
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, colLie_monomial, implies_true]
end GlobalTheory.Harm
