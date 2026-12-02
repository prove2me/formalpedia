-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHit_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:24:52.436146+00:00
-- url     : https://prove2.me/submissions/26eddd17-7e18-4139-a928-e5a9e1f37932

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) {t : ℕ} (ht : t ≤ n)
    (hpos : onePosition γ t = k) : firstHit γ k hk ≤ t := by
  exact Finset.min'_le _ t (mem_hitTimes.mpr ⟨ht, hpos⟩)
end SquareMaximality.ClosedWalk
