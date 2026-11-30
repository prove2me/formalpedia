-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.mem_KS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:13.195312+00:00
-- url     : https://prove2.me/submissions/5e4b68af-9d48-4b79-8833-d53661dca5d5

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_8f.hex_c8.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_bary_sum
import Theorems.hex_6c.hex_a1.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_bary_nonneg
import Theorems.hex_4d.hex_96.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_pt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (A : Fin (q + 1) → V →L[ℝ] V) (B : Set V) {t : Fin q → ℝ} (ht : t ∈ Sx q)
    {y : Fin (q + 1) → V} (hy : ∀ j, y j ∈ B) :
    A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)) ∈ KS A B :=
  ⟨bary t, bary_nonneg ht, bary_sum t, y, hy, pt_eq t (fun j => A j (y j))⟩
end PositivityTheory.KB.LocalOverlapAverage.SimpM
