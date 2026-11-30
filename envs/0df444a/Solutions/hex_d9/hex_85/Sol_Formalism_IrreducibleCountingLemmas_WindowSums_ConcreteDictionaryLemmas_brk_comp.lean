-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.brk_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:02:29.916881+00:00
-- url     : https://prove2.me/submissions/ba8d9885-bdbc-46e6-9d36-a6bff8af9606

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Theorems.hex_f1.hex_14.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_hasSubst
import Theorems.hex_f9.hex_12.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_bin_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (a b : ℤ_[l]) : subst (brk l b) (brk l a) = brk l (a * b) := by
  have hs := brk_hasSubst b
  change subst (brk l b) (binomialSeries ℤ_[l] a - 1) = _
  rw [subst_sub hs, bin_comp, ← map_one C, subst_C]
  simp [brk]
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
