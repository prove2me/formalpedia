-- Prove2me | Theorems.hex_08.hex_40.Thm_ScroogeSRQC_Main_claim_1
-- name    : ScroogeSRQC.Main.claim_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:54.416771+00:00
-- url     : https://prove2.me/theorems/084081d0-5359-56ca-9f7a-6a293af54182
-- title:
--   Claim 1 (proof of Theorem 1) — each column term of Algorithm 1's error is at most $\epsilon/(2\sqrt n)$
-- statement:
--   **Claim 1.** Assume the (Haar) Scrooge Hypothesis with threshold depth $d^*$, let $d>d^*$ and $\alpha>0$, and for $n$ qubits put $\epsilon=n^{-\alpha}$. There are constants $c_1,c_2>0$ and $\beta_0$ such that for every $\beta\ge\beta_0$ there is $N_0$ with the following property. For $n\ge N_0$, with $w^*=\lceil c_1\log(n/\epsilon)\rceil$ and $L=\lceil c_2\log(n/\epsilon)\rceil$, for every set $S\subseteq[n]$ satisfying Conditions (1)–(2) of the end matter and every column $L\le j\le\sqrt n$,
--   $$\mathbb E_U\,\mathbb E_{x_{B(j)}x_{C(j)}\sim p_{B(j)C(j)}}\big\|p_{A_1(j)|B(j)}-p_{A_1(j)|B(j)C(j)}\big\|_1\le\frac{\epsilon}{2\sqrt n},$$
--   where $U$ is a depth-$d$ 2D brickwork circuit with Haar-random gates on the $\sqrt n\times\sqrt n$ grid, $A_1(j),B(j),C(j)$ are the regions of step $j$ of Algorithm 1 and $\|\cdot\|_1$ is as in Eq. (14).
--
--   Summed over the columns (Eq. (13)) this bounds the total variation error of the column-by-column sampler by $\epsilon/2$, the core of the paper's efficient simulation of noisy shallow 2D circuits.
--
--   Differences from the source:
--   - reading: 'suitable constants c1, c2 and β sufficiently large' → ∃ c1, c2 > 0, ∃ β0, ∀ β ≥ β0 (c1, c2 may depend on d and α); reason: standard reading of the quantifiers of the claim
--   - reading: the claim for every n (implicit) → for n ≥ N0, with N0 depending on d, α, c1, c2 and β; reason: the proof uses Θ(√n) boundaries and exp(−Ω(√n)) terms and needs C(j) to contain an l_C × l_C square with l_C of order log(n/ε) away from the w*-neighbourhoods of S, which holds only for n large; the claim is part of an asymptotic theorem
--   - generalization: S satisfying Conditions (1)–(3) → S satisfying Conditions (1)–(2); reason: Condition (3) is used only for the runtime analysis (PDF p. 10); sets satisfying (1)–(3) are instances
--   - encoding: log(n/ε), w* = c1 log(n/ε), L = c2 log(n/ε), ‖·‖₁ (Eq. (14)), d* = O(1) → natural logarithm, ceilings as in lines 1–2 of Algorithm 1, the sum of absolute differences, and d* the threshold of the hypothesis; reason: the base of the logarithm is absorbed in c1, c2 and β; same instances
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, end matter, PDF p. 9, Claim 1 (setting PDF p. 8, Algorithm 1 and Eqs. (13)–(14) PDF p. 9)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit
import Definitions.hex_36.hex_53.Def_ScroogeSRQC_Main_Hypothesis
import Definitions.hex_f6.hex_14.Def_ScroogeSRQC_Main_Algorithm1

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory

/-- **Claim 1** (arXiv:2608.12255v1, end matter, proof of Theorem 1, PDF p. 9). Suppose the (Haar)
Scrooge Hypothesis holds with threshold depth `d*`, let `d > d*` and `α > 0`, and set
`ε = n^{-α}` for `n = m²`. There are constants `c₁, c₂ > 0` and `β₀` such that for every
`β ≥ β₀` there is `N₀` with the following property. For `n ≥ N₀`, with `w* = ⌈c₁ log(n/ε)⌉` and
`L = ⌈c₂ log(n/ε)⌉`, for every noise set `S` satisfying Conditions (1)–(2) and every column
`L ≤ j ≤ √n`,
`E_U E_{x_{B(j)} x_{C(j)} ∼ p_{B(j)C(j)}} ‖p_{A1(j)|B(j)} - p_{A1(j)|B(j)C(j)}‖₁ ≤ ε/(2√n)`
for depth-`d` brickwork circuits with Haar-random gates (`‖·‖₁` as in Eq. (14)). -/
theorem claim_1 (dstar : ℕ) (hSH : ScroogeHypothesisHaar dstar) (d : ℕ) (hd : dstar < d)
    (α : ℝ) (hα : 0 < α) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ β0 : ℝ, ∀ β : ℝ, β0 ≤ β → ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m ^ 2 →
      let ε : ℝ := ((m : ℝ) ^ 2) ^ (-α)
      let w : ℕ := ⌈c1 * logNEps m ε⌉₊
      let L : ℕ := ⌈c2 * logNEps m ε⌉₊
      ∀ S : Finset (GQ m), Alg1Conditions12 β ε S → ∀ j : ℕ, L ≤ j → j ≤ m →
        expCondGap haarGateLaw m d (alg1A1 S j) (alg1B S w j) (alg1C S w j) ≤
          ε / (2 * (m : ℝ)) := by sorry

end ScroogeSRQC.Main
