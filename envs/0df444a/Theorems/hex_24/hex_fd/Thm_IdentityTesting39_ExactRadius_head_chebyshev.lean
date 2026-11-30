-- Prove2me | Theorems.hex_24.hex_fd.Thm_IdentityTesting39_ExactRadius_head_chebyshev
-- name    : IdentityTesting39.ExactRadius.head_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:45.189927+00:00
-- url     : https://prove2.me/theorems/24fd2ef9-bddf-5d1f-9fd8-018ff97049e2
-- title:
--   Chebyshev bound for the total excess of independent two-point tail laws
-- statement:
--   Let $\iota$ be a finite label set with head label $i_0$, let $q\in\mathbb R^\iota$ and $\varepsilon\in\mathbb R$, and let $U_i\sim\mathrm{TP}(\ell_i,u_i,p_i)$, $i\ne i_0$, be independent two-point laws with $p_i\in[0,1]$ (and $U_{i_0}=0$). Write $X=\sum_{i\ne i_0}(U_i-q_i)_+$ for the total tail excess, with mean $\mathbb E X=\sum_{i\ne i_0}\mathbb E(U_i-q_i)_+$ and variance $\operatorname{Var}X=\sum_{i\ne i_0}\operatorname{Var}(U_i-q_i)_+$. If $\mathbb E X>\varepsilon$, then
--
--   $$\Pr(X\le\varepsilon)\le\frac{\operatorname{Var}X}{(\mathbb EX-\varepsilon)^2}.$$
--
--   This converts the strict excess margin created in §6.2 into a bound on the probability that a draw fails to be a strict alternative.
--
--   **Formalization Note** The laws are the coordinates of a product measure `Measure.pi`, with the Dirac mass at $0$ in the head coordinate.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.2 (printed p.8: 'The total excess has variance at most the total coordinate variance ... Its probability of being at most ε is therefore at most L^{-2}')

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §6.2, printed p.8: Chebyshev's inequality for the total tail excess of independent laws. -/
theorem head_chebyshev {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (lo hi p : ι → ℝ) (hp : ∀ i, i ≠ i₀ → 0 ≤ p i ∧ p i ≤ 1)
    (hgap : ε < ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i)) :
    (Measure.pi (fun i => if i = i₀ then Measure.dirac 0 else twoPointLaw (lo i) (hi i) (p i))
      {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤
      (∑ i ∈ Finset.univ.erase i₀, tpExcessVar (q i) (lo i) (hi i) (p i)) /
        (∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) - ε)^2 := by sorry

end IdentityTesting39.ExactRadius
