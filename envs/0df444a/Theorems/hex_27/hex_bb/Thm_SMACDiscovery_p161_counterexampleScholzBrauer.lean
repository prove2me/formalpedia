-- Prove2me | Theorems.hex_27.hex_bb.Thm_SMACDiscovery_p161_counterexampleScholzBrauer
-- name    : SMACDiscovery.p161_counterexampleScholzBrauer
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:51:24.715599+00:00
-- url     : https://prove2.me/theorems/27bbf92c-752e-5a95-9587-5d5a4e466b0f
-- title:
--   SMAC 161　Scholz–Brauer予想
-- statement:
--   最短加算鎖長をℓとし、不等式 ℓ(2ⁿ−1) ≤ n−1+ℓ(n) に反する正整数nの存在を問う。加算では同じ先行項を2回使ってよい。
-- source:
--   SMAC数学探索計画、2026-12-02、第8節 No.161。 https://oeis.org/ https://prove2.me/my-missions/59a8a9de-2128-42ac-8e1b-89bc856d109d

import Mathlib

namespace SMACDiscovery

theorem p161_counterexampleScholzBrauer :
  let chain : ℕ → ℕ → Prop := fun n r =>
    ∃ f : Fin (r+1) → ℕ, f 0 = 1 ∧ f (Fin.last r) = n ∧ StrictMono f ∧
      ∀ i : Fin (r+1), 0 < i.val → ∃ j k : Fin (r+1), j < i ∧ k < i ∧ f i = f j + f k
  ∃ n r : ℕ, 1 ≤ n ∧ chain n r ∧ (∀ s < r, ¬ chain n s) ∧
    ∀ s : ℕ, s ≤ n-1+r → ¬ chain (2^n-1) s := by sorry

end SMACDiscovery
