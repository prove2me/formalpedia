-- Prove2me | Theorems.hex_0f.hex_bc.Thm_HumanAIProd_lemma_5_4
-- name    : HumanAIProd.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:54.518848+00:00
-- url     : https://prove2.me/theorems/0fbcd66e-a739-5933-8a1e-af1ccbbb9ca8
-- title:
--   Lemma 5.4 — effort–skill reversal: non-monotonic effort beyond a threshold ã iff Condition 5.3
-- statement:
--   Let $p(x)=\min(1,\beta x)$, $c(e)=\gamma e$ with $\beta>\gamma>0$, $v(s)\in[1/2,1]$ increasing, concave and differentiable with $v(0)=1/2$, and $0<q<1$.
--   1. If Condition 5.3 holds, there is $\tilde a\ge0$ such that $e^\star_v(s,\bar a,q)$ is non-monotonic in $s$ for every $\bar a>\tilde a$ and (weakly) decreasing in $s$ for every $0\le\bar a\le\tilde a$.
--   2. Otherwise, $e^\star_v(s,\bar a,q)$ is (weakly) decreasing in $s$ for every $\bar a\ge0$.
--
--   Differences from the source:
--   - encoding: p(x) = min(1, βx) on x ≥ 0 → fun x => min 1 (β * x) on ℝ; reason: only evaluated at x ≥ 0
--   - encoding: Condition 5.3 with s̃ = v⁻¹(·), v⁻¹ = ∞ when not achieved, and the quotient ((1 − 2q)v(s̃) + q)/((1 − 2q)v'(s̃)) → Condition53: s̃ finite (least crossing point) and, in case (b), the quotient multiplied out; reason: never lets 1/0 = 0 make the bound true; s̃ = ∞ makes the condition false as intended
--   - reading: 'e⋆_v decreasing in s' → AntitoneOn (s ↦ e⋆_v(s, ā, q)) [0, ∞) (weak); reason: e⋆_v is 0 for all s ≥ 1/β, so only the weak reading can hold; the proofs (pp. 43, 45) use it weakly
--   - encoding: 'non-monotonic in s' → neither MonotoneOn nor AntitoneOn on [0, ∞); reason: skills are ≥ 0 (v is defined on [0, ∞))
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma 5.4, p. 20

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Lemma 5.4 (arXiv:2605.11350v2, p. 20). Let `p(x) = min(1, βx)`, `c(e) = γe` with `β > γ > 0`,
`v(s) ∈ [1/2, 1]` increasing, concave and differentiable with `v(0) = 1/2`, and `0 < q < 1`.
1. If Condition 5.3 holds, there is `ã ≥ 0` such that `e⋆_v(·, ā, q)` is non-monotonic in `s` for
   every `ā > ã` and (weakly) decreasing in `s` for every `0 ≤ ā ≤ ã`.
2. Otherwise `e⋆_v(·, ā, q)` is (weakly) decreasing in `s` for every `ā ≥ 0`. -/
theorem lemma_5_4 (β γ q : ℝ) (v : ℝ → ℝ) (hγ : 0 < γ) (hβ : γ < β) (hv : IsAccuracy v)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (Condition53 v β γ q →
        ∃ atil : ℝ, 0 ≤ atil ∧
          (∀ abar, atil < abar →
            NonMonotonic (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q)) ∧
          (∀ abar, 0 ≤ abar → abar ≤ atil →
            AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0))) ∧
      (¬ Condition53 v β γ q → ∀ abar, 0 ≤ abar →
        AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0)) := by sorry

end HumanAIProd
