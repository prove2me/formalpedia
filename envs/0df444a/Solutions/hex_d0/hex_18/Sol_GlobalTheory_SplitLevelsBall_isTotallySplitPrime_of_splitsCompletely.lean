-- Prove2me | solution 1 for GlobalTheory.SplitLevelsBall.isTotallySplitPrime_of_splitsCompletely
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:48:30.624808+00:00
-- url     : https://prove2.me/submissions/18875443-bb15-424b-abad-5eea799aad9e

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_42.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTotallySplitRationalPrimeOfSplitsCompletely
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_SplitLevelsBall_setOf_prime_mem_eq_primesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.SplitLevelsBall
namespace GlobalTheory.SplitLevelsBall
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] (g : ℕ), SplitsCompletely E g → GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsTotallySplitPrime E g := by
  intro E _ _ g ⟨hg, hc⟩
  exact ⟨hg, by rw [← setOf_prime_mem_eq_primesOver E g hg]; exact hc⟩
end GlobalTheory.SplitLevelsBall
