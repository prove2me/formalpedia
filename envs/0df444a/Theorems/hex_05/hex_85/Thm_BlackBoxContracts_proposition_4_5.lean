-- Prove2me | Theorems.hex_05.hex_85.Thm_BlackBoxContracts_proposition_4_5
-- name    : BlackBoxContracts.proposition_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:09.573805+00:00
-- url     : https://prove2.me/theorems/0585f205-0cfb-569f-9ec9-33ddd89c8919
-- title:
--   Proposition 4.5 — subadditive rewards: every CCE under every contract is matched by a PNE within a factor 1/(56n)
-- statement:
--   Let $f\ge0$ be normalized, monotone and subadditive (arbitrary action sets), $c_j\ge0$, and $n\ge1$ the number of agents. For every contract $\alpha^\star$ and every CCE $D$ of $\alpha^\star$ there are a contract $\alpha$ and a PNE $S$ of $\alpha$ with $u_P(S,\alpha)\ge\frac1{56n}u_P(D,\alpha^\star)$.
--
--   Differences from the source:
--   - reading: the proposition's sentence names no reward class → subadditive rewards with arbitrary action sets; reason: Section 4 'Subadditive Rewards', the introduction (p. 6: 'with subadditive rewards … at most O(n), even for an arbitrary number of actions') and Appendix C
--   - reading: the gap is at most O(n) → every CCE is matched by a PNE (under some contract) up to the explicit factor 1/(56n); reason: Cases A, B, C of Appendix C give 4/17, 1/(20n), 1/(56n); the pointwise form implies the bound on the best values
--   - encoding: n agents → n = card ι with ι nonempty; reason: the paper has n ≥ 1 agents
-- source:
--   arXiv:2511.19358v1, Proposition 4.5, p. 21

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Proposition 4.5** (arXiv:2511.19358v1, p. 21; proof in Appendix C, pp. 30–31). The gap between
the principal's utility under the best CCE and under the best PNE is at most `O(n)`.

For subadditive rewards (Section 4) and arbitrary action sets: for every instance with `n ≥ 1` agents,
a non-negative, normalized, monotone, subadditive reward and non-negative additive costs, every
contract `α⋆` and every CCE `D` of `α⋆`, there are a contract `α` and a PNE `S` of `α` with
`u_P(S, α) ≥ (1/(56 n)) · u_P(D, α⋆)` (Cases A, B, C of Appendix C give `4/17`, `1/(20n)`,
`1/(56n)`). -/
theorem proposition_4_5 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype T]
    [DecidableEq T] (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (αs : ι → ℝ) (D : PMF (Finset T))
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsa : IsSubadditive f)
    (hc : ∀ j, 0 ≤ c j) (hαs : IsContract αs) (hD : (Model.additive owner f c).IsCCE αs D) :
    ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧ (Model.additive owner f c).IsPNE α S ∧
      (1 / (56 * (Fintype.card ι : ℝ))) * (Model.additive owner f c).principalUtilD αs D ≤
        (Model.additive owner f c).principalUtil α S := by sorry

end BlackBoxContracts
