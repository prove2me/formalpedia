-- Prove2me | Theorems.hex_1d.hex_5e.Thm_TFIMPhaseDiagram_Classical_theorem_12_count
-- name    : TFIMPhaseDiagram.Classical.theorem_12_count
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T14:14:52.694789+00:00
-- url     : https://prove2.me/theorems/1d5e1136-e372-441a-a5b1-1e8acc471afe
-- title:
--   Theorem 12 (part 2): partition-function estimation program
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)_{i\le n}$ be well-defined cycle specifications (ordinary or parity cycles, with finite or pinning fields and a positive normalizer). Let $\eta\ge0$ be such that every $K_i$ is bounded by the coupling $K_M(\eta)$, with the infinite bound when $\eta=0$, and let $J$ be a symmetric $n\times n$ matrix. Put $\pi=\bigotimes_i\pi_i$, the product of the cycle laws, and
--   $$W(s)=\frac1{2M}\sum_{i,j}J_{ij}\langle s_i,s_j\rangle,\qquad \mu_\lambda=T_{\lambda W}\pi,\qquad L=n\lceil\|J\|_\infty\rceil+1 .$$
--   Write $\Delta(J)$ for the spectral width of $J$ and $\alpha_M(\eta)$ for the mesh-dependent semi-log-concavity constant.
--
--   There is one uniform admissible Real-RAM program and an absolute constant $a$ with the following property. Suppose $(1-1/L)\Delta(J)\alpha_M(\eta)<1$, and put $C_*=(1-(1-1/L)\Delta(J)\alpha_M(\eta))^{-1}$. For all $\epsilon,\delta\in(0,1)$, the program halts within the explicit budget
--   $$\mathrm{countingBudget}=\mathrm{mixingBudget}\big(a,n,M,C_*,L,1/(8K)\big)\cdot K',$$
--   where $K$ and $K'$ are the sample counts of Proposition 16 at accuracy $\epsilon/2$. Its output $\widehat Z$ is measurable and satisfies
--   $$\Pr\big[\widehat Z=\exp(\pm\epsilon)\,\mathbb E_\pi e^{W}\big]\ge 1-\delta .$$
--
--   This is the counting clause, part 2 of Theorem 12, with time $O(C_*n^2M\log(L/\epsilon)L^2\epsilon^{-2}\log(1/\delta))$.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12, part 2; proof p.9 (Section A.2 'Proof of Theorem 12')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 2: partition-function estimation (uniform program). -/
theorem theorem_12_count :
  ∃ (Pcount : RAMProgram) (a : ℕ), Admissible Pcount ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    let π := systemBase K w
    let L := annealingLength J
    let input := systemInput K w J
    ((1-1/(L : ℝ))*spectralWidth J*alphaMesh M η < 1 →
      let C := 1/(1-(1-1/(L : ℝ))*spectralWidth J*alphaMesh M η)
      ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let b := countingBudget a n M L C ε δ
      let xs := input ++ [ε,δ]
      let out := ramOutput Pcount xs b
      HaltsWithin Pcount xs b ∧ Measurable out ∧
        1-δ ≤ MatMulTimeLP.tapeLaw.real {ω | ExpApprox ε (out ω)
          (∫ s, Real.exp (cycleInteraction J s) ∂π : ℝ)}) := by sorry
end TFIMPhaseDiagram.Classical
