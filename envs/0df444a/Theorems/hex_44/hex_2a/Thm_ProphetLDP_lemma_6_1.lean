-- Prove2me | Theorems.hex_44.hex_2a.Thm_ProphetLDP_lemma_6_1
-- name    : ProphetLDP.lemma_6_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:59.628826+00:00
-- url     : https://prove2.me/theorems/442a238f-0d0a-5169-94a2-0bad992af510
-- title:
--   Lemma 6.1 — under Assumption 1 the private prophet's coordinate functional is a sum of sub-linear terms
-- statement:
--   Assume (Assumption 1) every law $F_j$ is carried by a finite set $S=\{v_1,\dots,v_m\}\subset\mathbb R_{\ge0}$, each point of $S$ an atom of some $F_j$. Let $\varepsilon\ge0$, $i\in[n]$ and fix discrete $\varepsilon$-LDP mechanisms $Q_j$ ($j\ne i$, outputs in $\mathbb N$). There is $\mu:\mathbb R^S\to\mathbb R$, positively homogeneous on $[0,1]$ ($\mu(\lambda q)=\lambda\mu(q)$, $\lambda\in[0,1]$) and sub-additive ($\mu(q+q')\le\mu(q)+\mu(q')$), such that for every discrete $\varepsilon$-LDP mechanism $Q_i$
--   $$L(Q_1,\dots,Q_n)=\sum_{z\in\mathbb N}\mu(Q_{i,z}),\qquad Q_{i,z}=(Q_i(z\mid v))_{v\in S},$$
--   the series converging unconditionally.
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: X = {v_1, …, v_m}, Q_{i,z} ∈ R^m → a Finset S of ℝ≥0 carrying every F_j, each point an atom; vectors S → ℝ indexed by S; reason: the alphabet is the union of the supports, listed by its elements instead of v_1 ≤ ⋯ ≤ v_m
--   - encoding: Q_ε^disc: ε-LDP over the alphabet X, Range(Q) ⊂ N → IsLDP ε on Kernel ℝ≥0 ℕ (privacy over all values x ≥ 0); reason: a mechanism on X extends to ℝ≥0 (e.g. by Q(·|v_1) off X) keeping ε-LDP, and values off S have probability 0, so L is unchanged
--   - encoding: L_i(Q_i) = Σ_{z∈Range(Q_i)} μ(Q_{i,z}) → HasSum (fun z : ℕ => μ (Q_{i,z})) (L F (update Q i Qi)).toReal; reason: z outside the range has Q_{i,z} = 0 and μ(0) = 0 by homogeneity; HasSum avoids the junk value of a divergent tsum; L is finite under InClass
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Lemma 6.1, p. 15

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Lemma 6.1** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Lemma 6.1, p. 15, PDF 16; Assumption 1 and `Q_ε^disc`, p. 15).

"For `i ∈ [n]`, and `Q_1, …, Q_{i−1}, Q_{i+1}, …, Q_n ∈ Q_ε^disc`, the functional `L_i : Q_i ∈ Q_ε^disc ↦ L(Q_1, …, Q_n)`
satisfies `L_i(Q_i) = Σ_{z∈Range(Q_i)} μ(Q_{i,z})` where `Q_{i,z} = (Q_i(z|v_1), …, Q_i(z|v_m))` and `μ` is sub-linear
that is `∀ q, q′ ∈ R^m` and `λ ∈ [0, 1]`, `μ(λq) = λμ(q)` (homogeneity), `μ(q + q′) ≤ μ(q) + μ(q′)` (sub-additivity)."

**Formalization Note.**
* Assumption 1 (finite support): `S = {v_1, …, v_m}` is a finite set carrying every law
  (`F j Sᶜ = 0`), each of its points an atom of some `F j` (so `S` is the paper's data alphabet `X`).
  Vectors in `ℝ^m` are indexed by `S` (`S → ℝ`), and `Q_{i,z} = (Q_i({z} | v))_{v ∈ S}`.
* `Q_ε^disc` is `ε`-LDP kernels into `ℕ`. The other users' mechanisms are the `Q j`, `j ≠ i`;
  `Function.update Q i Qi` puts `Qi` at position `i`. `μ` is chosen once for `F` and the `Q j`,
  `j ≠ i`, and the identity holds for every `Qi ∈ Q_ε^disc`.
* The sum over `z ∈ Range(Q_i)` is over all `z ∈ ℕ` (an output of probability zero under every
  `v ∈ S` contributes `μ(0) = 0` by homogeneity), as an unconditional sum (`HasSum`) whose value is
  the real number `L(Q)` (finite under `InClass`). `ε ≥ 0` (§6). -/
theorem lemma_6_1 (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F)
    (S : Finset ℝ≥0) (hS : ∀ j, F j (↑S)ᶜ = 0) (hSatom : ∀ v ∈ S, ∃ j, F j {v} ≠ 0)
    (i : Fin n) (Q : Fin n → Kernel ℝ≥0 ℕ) (hQ : ∀ j, j ≠ i → IsLDP ε (Q j)) :
    ∃ μ : (S → ℝ) → ℝ,
      (∀ (c : ℝ) (q : S → ℝ), c ∈ Set.Icc (0 : ℝ) 1 → μ (c • q) = c * μ q) ∧
      (∀ q q' : S → ℝ, μ (q + q') ≤ μ q + μ q') ∧
      ∀ Qi : Kernel ℝ≥0 ℕ, IsLDP ε Qi →
        HasSum (fun z : ℕ => μ (fun v : S => (Qi (v : ℝ≥0) {z}).toReal))
          (L F (Function.update Q i Qi)).toReal := by sorry

end ProphetLDP
