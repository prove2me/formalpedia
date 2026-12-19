-- Prove2me | Theorems.hex_33.hex_f3.Thm_MixedPB_seq_phragmen_adapted_condition_matches_original
-- name    : MixedPB.seq_phragmen_adapted_condition_matches_original
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:57:46.849932+00:00
-- url     : https://prove2.me/theorems/33f37c99-a15e-5ada-bad3-840e0b734435
-- title:
--   Sequential Phragmén: the adapted condition matches the original one without overloaded voters
-- statement:
--   In the adapted Sequential Phragmén rule (Appendix E), the affordability condition with the cutoff $\max(0,\cdot)$ coincides with the original condition of Sequential Phragmén as long as no voter's load exceeds the current time. That invariant is preserved by the load update.
--
--   Let $(\ell_i)_{i\in N}$ be voter loads and $t$ a time with $\ell_i\le t$ for every voter $i$. Then:
--
--   1. For every project $q$ and every time $s\ge t$,
--   $$
--   \sum_{i\in N_q}\max(0,\,s-\ell_i)=\sum_{i\in N_q}(s-\ell_i).
--   $$
--   So the adapted condition is the original condition $\sum_{i\in N_q}(s-\ell_i)=c(q)$.
--   2. If project $p$ is bought at time $t$ and the loads are updated to $\ell'_i=\max(\ell_i,t)$ for $i\in N_p$ (and $\ell'_i=\ell_i$ otherwise), then $\ell'_i\le t$ for every voter.
--   3. Consequently, for every project $q$ and every time $s\ge t$,
--   $$
--   \sum_{i\in N_q}\max(0,\,s-\ell'_i)=\sum_{i\in N_q}(s-\ell'_i).
--   $$
--
--   Without pre-selected projects all initial loads are $0$. Since selection times never decrease, this invariant holds throughout the run. So in that case the adapted rule is exactly the original Sequential Phragmén, and the adaptation only changes the rule's behaviour when pre-allocation creates voters whose load exceeds the current time.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén' (original condition sum_{i in N_p} b_i - l_i = c(p) vs adapted sum_{i in N_p} max(0, b_i - l_i) = c(p))

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

open MixedPB

namespace MixedPB

theorem seq_phragmen_adapted_condition_matches_original {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) (hle : ∀ i, ℓ i ≤ t) :
    (∀ q : P, ∀ s, t ≤ s →
      ∑ i ∈ supporters I q, max 0 (s - ℓ i) = ∑ i ∈ supporters I q, (s - ℓ i)) ∧
    (∀ i, (if i ∈ supporters I p then max (ℓ i) t else ℓ i) ≤ t) ∧
    (∀ q : P, ∀ s, t ≤ s →
      ∑ i ∈ supporters I q, max 0 (s - (if i ∈ supporters I p then max (ℓ i) t else ℓ i))
        = ∑ i ∈ supporters I q, (s - (if i ∈ supporters I p then max (ℓ i) t else ℓ i))) := by sorry

end MixedPB
