-- Prove2me | solution 1 for ProperEqExtensive.Sec4.behavioral_sum_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:52:51.638942+00:00
-- url     : https://prove2.me/submissions/3071ab51-b061-4c76-a5e5-4dde2f604d35

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem behavioral_sum_one' (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (j : Fin T.k)
    (hpos : 0 < x (T.parent j)) :
    (∑ σ ∈ T.acts j, x σ / x (T.parent j)) = 1 ∧ ∀ σ ∈ T.acts j, 0 ≤ x σ / x (T.parent j) := by
  obtain ⟨-, hflow, hnn⟩ := hx
  refine ⟨?_, fun σ _ => div_nonneg (hnn σ) hpos.le⟩
  rw [← Finset.sum_div, ← hflow j, div_self hpos.ne']

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (j : Fin T.k)
    (hpos : 0 < x (T.parent j)) :
    (∑ σ ∈ T.acts j, x σ / x (T.parent j)) = 1 ∧ ∀ σ ∈ T.acts j, 0 ≤ x σ / x (T.parent j) :=
  ProperEqExtensive.Sec4.behavioral_sum_one' T x hx j hpos
