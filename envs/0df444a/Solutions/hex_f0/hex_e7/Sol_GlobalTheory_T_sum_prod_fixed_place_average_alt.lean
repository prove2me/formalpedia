-- Prove2me | solution 1 for GlobalTheory.T.sum_prod_fixed_place_average_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:26:19.496643+00:00
-- url     : https://prove2.me/submissions/8149fde9-df98-4405-8577-38426e8ecf62

import Mathlib
import Definitions.hex_5d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumProdFixedPlaceAverage
import Mathlib
import Definitions.hex_61.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumProdFixedPlaceAverageStatement
import Theorems.hex_3e.hex_97.Thm_GlobalTheory_sum_prod_fixed_place_average


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] {V : Type} [AddCommGroup V] [Module ℂ V] (a : ∀ i, G i → ℂ) (f : (∀ i, G i) → V), (∀ i (γ : ∀ i, G i), γ i = 1 → ∑ β : G i, a i β • f (Function.update γ i β) = f γ) → ∑ γ : (∀ i, G i), (∏ i, a i (γ i)) • f γ = f 1 := by
  first | exact @GlobalTheory.sum_prod_fixed_place_average | exact GlobalTheory.sum_prod_fixed_place_average | (intros; apply GlobalTheory.sum_prod_fixed_place_average <;> assumption)
end _root_.GlobalTheory.T
