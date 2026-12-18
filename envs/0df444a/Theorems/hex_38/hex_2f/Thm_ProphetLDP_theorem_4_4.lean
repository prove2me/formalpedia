-- Prove2me | Theorems.hex_38.hex_2f.Thm_ProphetLDP_theorem_4_4
-- name    : ProphetLDP.theorem_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:30.933612+00:00
-- url     : https://prove2.me/theorems/382fb5f9-f0a6-5d5a-9370-cf544a637005
-- title:
--   Theorem 4.4 — optimal ε-LDP stopping: randomized response at threshold W_{i+1}, stop at the first report 1; W_ε = W_1
-- statement:
--   Let $\varepsilon\ge0$ and $X\in\mathcal C_n$. Let $W_{n+1}(X)=0$ and $W_i(X)=\max(\mathbb E[X_i],W_{i+1}(X),\mathbb E[\varphi(X_i,W_{i+1}(X))])$ (eq. (16)). The mechanisms $Q^*_i=R_{W_{i+1}(X),\varepsilon}$ are $\varepsilon$-LDP, the rule $\tau^*=\min\{i:Z_i=1\}$ ($\infty$ if no report is $1$) is a stopping rule adapted to $\sigma(Z_{1:i})$, the pair $(Q^*,\tau^*)$ attains the maximum in (7): $\mathbb E[X_{\tau^*}]=\mathcal W_\varepsilon(X)$, and $\mathcal W_\varepsilon(X)=W_1(X)$.
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: X = X_{1:n} with joint law F_1 ⊗ ⋯ ⊗ F_n, agents 1..n → F : Fin n → Measure ℝ≥0 (0-based positions), values built on the product law; reason: the paper notes every value depends only on the laws (p. 5); same instances
--   - encoding: W_i, i ∈ [n+1], 1-based; Q*_i = R_{W_{i+1}(X),ε} → Wseq ε F j = W_{j+1}; Qs i = R ε (F i) (Wseq ε F (i+1)) for 0-based i; W_1 = Wseq ε F 0; reason: index shift only
--   - encoding: (Q*, τ*) are solution to the maximization problem (7) → ∀ i, IsLDP ε (Qs i), IsStoppingRule τs, and stopValue F Qs τs = W ε F; reason: a solution is a feasible pair whose value equals the optimum
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Theorem 4.4, p. 11

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Theorem 4.4** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Theorem 4.4, p. 11, PDF 12).

"Let `X ∈ C_n` with joint distribution `F_1 ⊗ ⋯ ⊗ F_n` and let `(W_i(X))_{i∈[n+1]}` be a sequence such that
`W_{n+1}(X) = 0` and for `i ∈ [n]`, `W_i(X) = max(E[X_i], W_{i+1}(X), E[φ(X_i, W_{i+1}(X))])` (16). The mechanisms
`(Q*_i = R_{W_{i+1}(X),ε})_{i∈[n]}` … together with the stopping rule `τ* = min{i ∈ [n] : Z_i = 1}` where
`(Z_i | X_i = x) ∼ Q*_i(· | x)` are solution to the maximization problem Equation (7). Furthermore
`W_ε(X) = W_1(X)`."

**Formalization Note.** Positions are 0-based: `Wseq ε F j` is the paper's `W_{j+1}(X)`, so the
mechanism of the paper's user `i + 1` is `Qs i = R_{W_{i+2}(X),ε} = R ε (F i) (Wseq ε F (i + 1))`, and
`Wseq ε F 0` is `W_1(X)`. "Are solution to (7)" is stated as: every `Q*_i` is `ε`-LDP, `τ*` is a stopping
rule adapted to `σ(Z_{1:i})`, and the expected stopped value of `(Q*, τ*)` equals `W_ε(X)`, the supremum
in (7), so the pair attains it. `τ* = ∞` (`⊤`) when no
`Z_i = 1`. `ε ≥ 0` (§3.3). -/
theorem theorem_4_4 (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    let Qs : Fin n → Kernel ℝ≥0 Bool := fun i => R ε (F i) (Wseq ε F (i.val + 1))
    let τs : (Fin n → ℝ≥0 × Bool) → WithTop (Fin n) := firstTrue (fun i ω => (ω i).2)
    (∀ i, IsLDP ε (Qs i)) ∧
      IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2) τs ∧
      stopValue F Qs τs = W ε F ∧
      W ε F = Wseq ε F 0 := by sorry

end ProphetLDP
