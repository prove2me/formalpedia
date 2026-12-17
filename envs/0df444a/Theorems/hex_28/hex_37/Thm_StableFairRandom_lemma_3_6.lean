-- Prove2me | Theorems.hex_28.hex_37.Thm_StableFairRandom_lemma_3_6
-- name    : StableFairRandom.lemma_3_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:38.394479+00:00
-- url     : https://prove2.me/theorems/28378f87-91aa-5080-912d-c05636c67916
-- title:
--   Lemma 3.6 — the induced choice function is continuous, consistent, persistent and size-monotone
-- statement:
--   Let $g:\mathbb Z^A\to\mathbb R\cup\{-\infty\}$ be M♮-concave with $0\in\mathrm{dom}(g)\subseteq\{0,1,\dots,q\}^A$. Then the induced choice function $\widetilde C:\mathbb R^A_+\to\mathbb R^A_+$ is a choice function ($0\le\widetilde C(x)\le x$) and is continuous, consistent, persistent and size-monotone.
--
--   Differences from the source:
--   - encoding: choice function $C:\mathbb R^E_+\to\mathbb R^E_+$ and its conditions → a function on $\mathbb R^E$ whose conditions all quantify over nonnegative inputs only; continuity is `ContinuousOn C ℝ^E_+`; reason: values off $\mathbb R^E_+$ are never used; sequential continuity on a metric space is `ContinuousOn`
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Lemma 3.6, p. 11

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak

namespace StableFairRandom

open ConstrainedTrading

/-- **Lemma 3.6** (Imamura and Kawase, arXiv:2606.18574v2, Lemma 3.6, p. 11). Let
`g : ℤ^A → ℝ ∪ {−∞}` be M♮-concave with `0 ∈ dom(g) ⊆ {0,1,…,q}^A`. Then the induced
choice function `C̃ : ℝ^A_+ → ℝ^A_+` is continuous, consistent, persistent and size-monotone.

**Formalization Note.** `C̃` is `inducedChoice g`. "`C̃ : ℝ^A_+ → ℝ^A_+` is a choice
function" (`0 ≤ C̃(x) ≤ x` on `ℝ^A_+`, p. 8) is stated as the first conjunct; the four
Alkan–Gale conditions follow, each on `ℝ^A_+`. -/
theorem lemma_3_6 {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (g : (A → ℤ) → WithBot ℝ) (hg : MNatConcave g) (h0 : g 0 ≠ ⊥) (hdom : DomInBox q g) :
    IsChoiceFunction (inducedChoice g) ∧ IsContinuousCF (inducedChoice g) ∧
    IsConsistentCF (inducedChoice g) ∧ IsPersistentCF (inducedChoice g) ∧
    IsSizeMonotoneCF (inducedChoice g) := by sorry

end StableFairRandom
