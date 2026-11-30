-- Prove2me | Theorems.hex_33.hex_75.Thm_StatisticalLearning_iid_packing_kl_converse
-- name    : StatisticalLearning.iid_packing_kl_converse
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T17:44:42.53341+00:00
-- url     : https://prove2.me/theorems/3375438a-a357-580e-ac82-80755dc00eb3
-- title:
--   A common-reference KL lower bound for decoding a finite packing from independent samples
-- statement:
--   Let $P_1,\ldots,P_M$ and $Q$ be probability measures on the same measurable space, with $M\ge1$. Suppose the one-observation divergences satisfy $\mathrm{KL}(P_i\Vert Q)\le D$. A randomized decoder of $N$ independent observations outputs into a measurable space with pairwise disjoint measurable success regions $B_i$. If under each $P_i^{\otimes N}$ it puts probability at least $p$ in $B_i$, then $[p\log M-\log 2]_+\le N[D]_+$. The statement also covers zero samples. All logarithms are natural.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, Appendix C.1, Eqs. (S58)–(S61), and Appendix C.3, Eqs. (S110)–(S112). Common-reference formulation of the finite discrimination argument. https://arxiv.org/html/2603.18136v2#A3.SS3

import Mathlib

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal Function

namespace StatisticalLearning

/-- Finite packing bound for a randomized decoder of independent samples and a common one-sample KL reference. -/
theorem iid_packing_kl_converse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M : ℕ} (hM : 0 < M) (N : ℕ) (P : Fin M → Measure α) (Q : Measure α)
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (K : Kernel (Fin N → α) β) [IsMarkovKernel K] (B : Fin M → Set β)
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Disjoint on B))
    (p D : ℝ) (hD : ∀ i, klDiv (P i) Q ≤ ENNReal.ofReal D)
    (hs : ∀ i, ENNReal.ofReal p ≤ ((Measure.pi fun _ : Fin N => P i).bind K) (B i)) :
    ENNReal.ofReal (p * Real.log M - Real.log 2) ≤ (N : ℝ≥0∞) * ENNReal.ofReal D := by sorry

end StatisticalLearning
