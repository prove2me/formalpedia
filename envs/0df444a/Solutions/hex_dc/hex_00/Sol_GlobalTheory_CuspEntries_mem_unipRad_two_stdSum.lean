-- Prove2me | solution 1 for GlobalTheory.CuspEntries.mem_unipRad_two_stdSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:56.835011+00:00
-- url     : https://prove2.me/submissions/61c727cd-dffe-4739-9c2c-e80c3c30b058

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_91.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubsingletonJacquetIff
import Theorems.hex_8a.hex_6c.Thm_GlobalTheory_CuspEntries_blk_two_stdSum
import Theorems.hex_3e.hex_07.Thm_GlobalTheory_SmGL_CuspMax_mem_unipRad_iff_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CuspEntries
namespace GlobalTheory.CuspEntries
theorem _root_.solution {R : Type} [CommRing R] {r t N : ℕ} (h : r + t = N) (u : GL (Fin N) R) :
    u ∈ unipRad R (two (stdSum h)) ↔ ∀ a b : Fin N, ¬ ((a : ℕ) < r ∧ r ≤ (b : ℕ)) →
      (u : Matrix (Fin N) (Fin N) R) a b = (1 : Matrix (Fin N) (Fin N) R) a b := by
  rw [CuspMax.mem_unipRad_iff_entries]
  refine forall₂_congr fun a b => imp_congr_left (not_congr ?_)
  rw [blk_two_stdSum, blk_two_stdSum]
  by_cases h1 : r ≤ (a : ℕ) <;> by_cases h2 : r ≤ (b : ℕ) <;> simp [h1, h2] <;> omega
end GlobalTheory.CuspEntries
