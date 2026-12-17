-- Prove2me | Theorems.hex_0c.hex_7c.Thm_MmsApsXos_lemma_A_1
-- name    : MmsApsXos.lemma_A_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:02.003369+00:00
-- url     : https://prove2.me/theorems/0c7c6cc4-b85a-5270-ab3b-9b6a09d7d5d7
-- title:
--   APS does not drop when an item and an agent are removed
-- statement:
--   For any finite item set $M$, any item $e\in M$, any valuation $v$ (monotone, $v(\emptyset)=0$) and any $n\ge2$: $\mathrm{APS}(M\setminus\{e\},v,\frac1{n-1})\ge\mathrm{APS}(M,v,\frac1n)$.
--
--   Differences from the source:
--   - encoding: entitlement 1/(n−1) → n ≥ 2 and the real number 1/((n:ℝ) − 1); reason: 1/(n−1) is undefined for n = 1
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma A.1, p. 20

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares

namespace MmsApsXos

/-- **Lemma A.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma A.1,
p. 20). For any item `e ∈ M` and any valuation `v`, `APS(M \ {e}, v, 1/(n−1)) ≥ APS(M, v, 1/n)`.

**Formalization Note.** A valuation is monotone with `v(∅) = 0` (p. 3). The entitlement
`1/(n−1)` presupposes `n ≥ 2`; it is the real number `1/((n:ℝ) − 1)`. -/
theorem lemma_A_1 {m : ℕ} (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (hv : IsValuation v)
    (n : ℕ) (hn : 2 ≤ n) (e : Fin m) (he : e ∈ M) :
    AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) v M ≤
      AnyPriceShare.Bidding.anyPriceDual (1 / ((n : ℝ) - 1)) v (M.erase e) := by sorry

end MmsApsXos
