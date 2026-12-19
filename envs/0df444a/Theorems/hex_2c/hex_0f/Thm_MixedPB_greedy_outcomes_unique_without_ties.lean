-- Prove2me | Theorems.hex_2c.hex_0f.Thm_MixedPB_greedy_outcomes_unique_without_ties
-- name    : MixedPB.greedy_outcomes_unique_without_ties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:42:54.280862+00:00
-- url     : https://prove2.me/theorems/2c0f0aad-b1f2-5094-9b48-3848edfd38b2
-- title:
--   Greedy outcomes are unique when there are no ties
-- statement:
--   The run relations for Greedy keep **all** tie-breakings: at each step any project attaining the maximum may be chosen. This theorem shows that tie-breaking is the *only* source of non-determinism. Fix an instance $I$, a rule budget $B$ and a pre-selected set $P_0$.
--
--   1. Suppose the supporter counts $|N_p|$ are pairwise distinct. Then for each Greedy variant (standard, or with early stopping), any two outcomes of $\mathrm{Greedy}(B,P_0)$ on $I$ coincide.
--   2. Let $\mu$ be a satisfaction function whose values for money,
--   $$
--   v(p)=\frac{|N_p|\,\mu(p)}{c(p)},
--   $$
--   are pairwise distinct. Then any two outcomes of the value-for-money Greedy of Section 7.2 started from $P_0$ with budget $B$ coincide.
--
--   So, on instances without ties in the selection criterion, each of these rules is a well-defined function of $(I,B,P_0)$. Its results can then be stated for "the" outcome rather than for every tie-breaking.
--
--   **Formalization Note** The outcomes are `IsGreedyOutcome I v B P₀` (variants `.standard` and `.earlyStopping`) and `IsValueGreedyOutcome I μ B P₀`. "Pairwise distinct" is `Function.Injective` of `p ↦ (supporters I p).card`, respectively of `projectValue I μ`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Section 3 (Greedy with early stopping), Section 7.2 (Greedy for general satisfaction functions).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

namespace MixedPB

theorem greedy_outcomes_unique_without_ties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    ((Function.Injective fun p => (supporters I p).card) →
      ∀ (v : GreedyVariant) (B : ℝ) (P₀ T T' : Finset P),
        IsGreedyOutcome I v B P₀ T → IsGreedyOutcome I v B P₀ T' → T = T') ∧
    ∀ μ : P → ℝ, Function.Injective (projectValue I μ) →
      ∀ (B : ℝ) (P₀ T T' : Finset P),
        IsValueGreedyOutcome I μ B P₀ T → IsValueGreedyOutcome I μ B P₀ T' → T = T' := by sorry

end MixedPB
