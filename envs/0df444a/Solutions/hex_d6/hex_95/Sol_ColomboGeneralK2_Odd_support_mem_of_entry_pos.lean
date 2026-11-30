-- Prove2me | solution 1 for ColomboGeneralK2.Odd.support_mem_of_entry_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:52.289188+00:00
-- url     : https://prove2.me/submissions/bde3737a-245d-4d5d-b99d-42dfb2421666

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {r c : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ} (S : MonotoneColumnIntervalSupport A)
    {i : Fin r} {j : Fin c} (h : 0 < A i j) :
    S.lo j ≤ i ∧ i ≤ S.hi j := by
  constructor
  · by_contra hlo
    have hz := S.entry_zero i j (Or.inl (lt_of_not_ge hlo))
    exact (ne_of_gt h) hz
  · by_contra hhi
    have hz := S.entry_zero i j (Or.inr (lt_of_not_ge hhi))
    exact (ne_of_gt h) hz
end ColomboGeneralK2.Odd
