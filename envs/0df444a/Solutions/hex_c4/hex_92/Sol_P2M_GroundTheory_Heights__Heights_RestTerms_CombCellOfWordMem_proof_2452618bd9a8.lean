-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_CombCellOfWordMem_proof_2452618bd9a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T08:40:36.302907+00:00
-- url     : https://prove2.me/submissions/989143a7-f884-4686-a227-6db89bbe741a

import Mathlib
import Definitions.hex_bd.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsComb
import Definitions.hex_ff.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCombCellOfWordMem
import Theorems.hex_05.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_pcnt_lt_pcnt_of_eq_2f99943eebf6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open Finset Comb
namespace GroundTheory.Heights₂.Heights.RestTerms
namespace CombCellOfWordMem
theorem _root_.solution : CombCellOfWordMem.Statement := by
  intro m lam w hw t
  classical
  have hc : ∀ i, pcnt w (youngCells lam).card i = lam i := by
    have := hw
    simp only [latticeWords, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  have hlt : pcnt w t (w t) < lam (w t) := by
    have := Comb.pcnt_lt_pcnt_of_eq w t
    rwa [hc] at this
  have hle : lam (w t) ≤ ∑ i, lam i :=
    Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  simp only [youngCells, cellOfWord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and]
  exact ⟨lt_of_lt_of_le hlt hle, hlt⟩
end CombCellOfWordMem
end GroundTheory.Heights₂.Heights.RestTerms
