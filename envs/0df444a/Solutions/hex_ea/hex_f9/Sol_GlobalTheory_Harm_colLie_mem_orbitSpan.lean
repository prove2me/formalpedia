-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_mem_orbitSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:33:38.700793+00:00
-- url     : https://prove2.me/submissions/045c037f-87ed-42e1-a257-2eb5439ae56d

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_Harm_colLie_mem_of_colAct_mem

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
namespace GlobalTheory.Harm
theorem _root_.solution {K : Type*} [Field K] [Infinite K] [Fintype T] {n : ℕ} (h : p + q ≤ n)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (t : T) (k l : Fin n) {w : Poly K T p q (Fin n)}
    (hw : w ∈ orbitSpan K h c c') : colLie K p q t k l w ∈ orbitSpan K h c c' :=
  colLie_mem_of_colAct_mem _ (fun g _ hP => colAct_mem_orbitSpan h c c' g hP) t k l hw
end GlobalTheory.Harm
