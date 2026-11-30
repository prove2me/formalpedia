-- Prove2me | solution 1 for PvsNP.blockwise_hamming_dist_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:53:00.535053+00:00
-- url     : https://prove2.me/submissions/12551b4b-d8b7-456e-b975-8420161f5c88

import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace PvsNP

/-- Decoding a source coordinate into a fixed block multiplies its
possible Hamming contribution by at most the block width. -/
theorem blockwise_hamming_dist_le_internal {Index Offset Source Target : Type}
    [Fintype Index] [Fintype Offset] [DecidableEq Source] [DecidableEq Target]
    (decode : Index → Offset → Source → Target) (x y : Index → Source) :
    hammingDist (fun p : Index × Offset => decode p.1 p.2 (x p.1))
      (fun p : Index × Offset => decode p.1 p.2 (y p.1)) ≤
        hammingDist x y * Fintype.card Offset := by
  classical
  let changes := Finset.univ.filter (fun i => x i ≠ y i)
  have included : (Finset.univ.filter
      (fun p : Index × Offset => decode p.1 p.2 (x p.1) ≠ decode p.1 p.2 (y p.1))) ⊆
        changes ×ˢ (Finset.univ : Finset Offset) := by
    intro p hp
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_univ _⟩
    intro same
    exact (Finset.mem_filter.mp hp).2 (congrArg (decode p.1 p.2) same)
  have bound := Finset.card_le_card included
  rw [Finset.card_product, Finset.card_univ] at bound
  exact bound

end PvsNP

theorem solution {Index Offset Source Target : Type}
    [Fintype Index] [Fintype Offset] [DecidableEq Source] [DecidableEq Target]
    (decode : Index → Offset → Source → Target) (x y : Index → Source) :
    hammingDist (fun p : Index × Offset => decode p.1 p.2 (x p.1))
      (fun p : Index × Offset => decode p.1 p.2 (y p.1)) ≤
        hammingDist x y * Fintype.card Offset := by
  exact PvsNP.blockwise_hamming_dist_le_internal decode x y

#print axioms solution
