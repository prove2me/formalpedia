-- Prove2me | Theorems.hex_40.hex_49.Thm_TargetingNoTransfers_pure_price_variation
-- name    : TargetingNoTransfers.pure_price_variation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:04:36.531737+00:00
-- url     : https://prove2.me/theorems/4049ef64-d597-54f8-9f89-6f227cf4ac88
-- title:
--   First variation in a single pure option
-- statement:
--   Fix strictly positive option quantities $q$, a good $i$ and arbitrary supply prices $c$. Vary the amount of the $i$th option by $t$. The derivative of welfare net of expenditure is
--   $$\left.\frac{d}{dt}\right|_{0}[\Phi(U_{q+te_i})-c\cdot\Pi(U_{q+te_i})]=A_i-\sum_jJ_{ij}c_j.$$
--   This coordinate form of the first variation identifies any supporting supply multiplier at a pure-option optimum.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix B.3, Lemma 5 (p. 44), and Appendix F.2 (p. 69), identification of the multiplier.

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
open TargetingNoTransfers MeasureTheory

theorem TargetingNoTransfers.pure_price_variation {N : ℕ} (P : Primitives N) (hP : P.Standing)
    (q c : Pt N) (hq : ∀ j, 0 < q j) (i : Fin N) :
    HasDerivAt (fun t : ℝ =>
        welfareU P (Upure (q + t • basisVec i)) -
          dot c (supplyU P (Upure (q + t • basisVec i))))
      (valueA P q i - ∑ j, matJ P q i j * c j) 0 := by sorry
