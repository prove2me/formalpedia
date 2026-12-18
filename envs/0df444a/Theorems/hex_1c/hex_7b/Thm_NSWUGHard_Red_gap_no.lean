-- Prove2me | Theorems.hex_1c.hex_7b.Thm_NSWUGHard_Red_gap_no
-- name    : NSWUGHard.Red.gap_no
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:02:00.379559+00:00
-- url     : https://prove2.me/theorems/1c7bd996-76af-5fd9-96b5-22c1d2d5c8a9
-- title:
--   NO case of Theorem 1.3 for the concrete GAP instance
-- statement:
--   Under the Mossel bound for $(\varepsilon,d,\tau)$ and the NO case of Conjecture 2.1 for $\delta=\varepsilon\tau^2/(8d)$ (bi-regular, $R\ge1$, an edge), every feasible allocation of the concrete GAP instance has utilitarian welfare at most
--   $$\frac{129}{81}+3\varepsilon.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.3 (NO Case), pp. 21–22

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- NO case of Theorem 1.3 for the concrete GAP instance: every feasible allocation has welfare at
most `129/81 + 3ε`, given the Mossel bound for `(ε, d, τ)`. -/
theorem gap_no (ε τ : ℚ) (d : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hd : 1 ≤ d)
    (hM : ∀ (R : ℕ) (f : Cube 2 R → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ i : Fin R, degInfluence (q := 2) f d i ≤ (τ : ℝ)) →
      cubeExp (q := 2) f ^ 4 - (ε : ℝ) ≤
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j))
    (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (hNo : L.No ((ε * τ ^ 2 / (8 * d) : ℚ) : ℝ)) :
    (L.cGap ε (ε * τ ^ 2 / (8 * d))).Nonneg ∧
      ∀ X : Allocation (Fin (L.cGap ε (ε * τ ^ 2 / (8 * d))).n)
          (Fin (L.cGap ε (ε * τ ^ 2 / (8 * d))).m),
        GapFeasible (fun g => ((L.cGap ε (ε * τ ^ 2 / (8 * d))).size g : ℝ))
          (fun i => ((L.cGap ε (ε * τ ^ 2 / (8 * d))).cap i : ℝ)) X →
        utilitarianWelfare (L.cGap ε (ε * τ ^ 2 / (8 * d))).realVal X ≤ 129 / 81 + 3 * ε := by
  sorry

end NSWUGHard.Red
