-- Prove2me | Theorems.hex_19.hex_2c.Thm_ShapleyFair_lemma_3_5
-- name    : ShapleyFair.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:47.349658+00:00
-- url     : https://prove2.me/theorems/192c5f28-4c8e-5875-9ef4-d0465994ced6
-- title:
--   Lemma 3.5 (clarified: capped temporary bundles)
-- statement:
--   In a capped concave instance with aggregate demand strictly above one on every item, every fixed welfare-maximizing selection and item $e$ satisfy $\sum_i\widehat x_i(e)\le\ln(\sum_i d_i(e))+2$, where each temporary bundle is truncated coordinatewise by its agent's demand before averaging.
--
--   Differences from the source:
--   - reading: the page says welfare-maximizing temporary bundles may be assumed at most $d_i$ → temporary bundles are $\min\{x_i^\pi,d_i\}$; reason: an exact full-resource split cannot obey all coalition demand caps when their sum is below one, while capped utility is unchanged by this truncation.
-- source:
--   arXiv:2606.16743v1, Lemma 3.5, pp. 11-12

import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- Lemma 3.5 with capped temporary bundles `min{x_i^π,d_i}`. -/
theorem lemma_3_5 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (I : Instance n m)
    (hI : IsConcaveInstance I) (C : CappedData I) (hC : DemandsExceedSupply C)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ e, ∑ i, expectedCappedTemporary C X i e ≤
      Real.log (aggregateDemand C e) + 2 := by sorry

end ShapleyFair
