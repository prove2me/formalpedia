-- Prove2me | Theorems.hex_26.hex_e9.Thm_MmsApsXos_theorem_1_3
-- name    : MmsApsXos.theorem_1_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:16.01594+00:00
-- url     : https://prove2.me/theorems/26e94baa-3df9-5a41-bb3e-85c3f75dae5f
-- title:
--   MMS ≥ α·APS for every XOS valuation and every n
-- statement:
--   Let $\alpha$ be as in Theorems 1.1 and 1.2. Then for any number of agents $n$, any item set $M$ and any XOS valuation $v$, $\mathrm{MMS}(M,v,1/n)\ge\alpha\cdot\mathrm{APS}(M,v,1/n)$. Formally: there is $\alpha>11/40$ for which the conclusions of Theorems 1.1 and 1.2 hold (with a common $n_\alpha$) and the gap inequality holds for every $n\ge1$.
--
--   Differences from the source:
--   - encoding: 'Let α be as in Theorem 1.1 and Theorem 1.2' → one ∃ α > 11/40 carrying the conclusions of Theorems 1.1 and 1.2 and the gap inequality; reason: the theorem refers to the α of the other two theorems; stating them together is how that reference is expressed
--   - encoding: any n → every n ≥ 1; reason: the entitlement 1/n requires a positive number of agents
--   - encoding: item set M, allocation (P_1,…,P_n) of M → items Fin m with M = univ, allocation a labelling P : Fin m → Fin n; reason: Lean convention; every finite item set and every partition of it into n labelled parts is covered
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem 1.3, p. 5

import Mathlib
import Definitions.hex_5f.hex_5f.Def_AnyPriceShare_Bidding_Basic
import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares

namespace MmsApsXos

/-- **Theorem 1.3** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem 1.3,
p. 5). "Let α be as in Theorem 1.1 and Theorem 1.2. For any n, M and any XOS valuation v it
holds that MMS(M, v, 1/n) ≥ α · APS(M, v, 1/n)."

**Formalization Note.** The `α` is the one of Theorems 1.1 and 1.2, so the statement is one
`∃ α > 11/40` carrying the conclusions of Theorem 1.1 and Theorem 1.2 (with a common `n_α`,
"Let α, n_α be as in Theorem 1.1", p. 5) together with the gap inequality for **every** number
of agents `n ≥ 1` and every XOS valuation on any finite item set `Fin m`. -/
theorem theorem_1_3 :
    ∃ α : ℝ, 11 / 40 < α ∧
      (∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
        ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
          (∃ P : Fin m → Fin n, ∀ i,
              α * LittleCharity.MMS.mms (v i) n Finset.univ ≤
                v i (AnyPriceShare.Bidding.allocBundle P i)) ∧
          (∃ P : Fin m → Fin n, ∀ i,
              α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) (v i) Finset.univ ≤
                v i (AnyPriceShare.Bidding.allocBundle P i))) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) (v : Finset (Fin m) → ℝ), DSICHardRev.IsXOS v →
        α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) v Finset.univ ≤
          LittleCharity.MMS.mms v n Finset.univ := by sorry

end MmsApsXos
