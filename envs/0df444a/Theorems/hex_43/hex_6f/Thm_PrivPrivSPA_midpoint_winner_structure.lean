-- Prove2me | Theorems.hex_43.hex_6f.Thm_PrivPrivSPA_midpoint_winner_structure
-- name    : PrivPrivSPA.midpoint_winner_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:47:31.70173+00:00
-- url     : https://prove2.me/theorems/436f6dac-3929-5379-8cf3-07fb8afe23e8
-- title:
--   Independent signals with a winner value strictly between the two highest signals
-- statement:
--   For every symmetric prior with nondegenerate maximum and every $\varepsilon>0$, there are independent uniform interval signals on $(a,b)$ with $a\ge\overline{\mathrm{WEL}}-\varepsilon$. Truthful bids satisfy the posterior bid restriction. With a unique signal winner $i$, that bidder has maximal value almost surely and
--   $$\mathbb E[v_i\mid s]=\tfrac12(\operatorname{secmax}(s)+\max_j s_j).$$
--   Thus changing the winner can impose strict losses even for small deviations.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Theorem 3.2 and Proposition 3.8, pp. 10, 19–20. Alternative conditional-mean construction for the theorem.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
import Theorems.hex_8a.hex_85.Thm_PrivPrivSPA_local_mean_kernel
import Theorems.hex_04.hex_4c.Thm_PrivPrivSPA_maximum_mean_and_dispersion
import Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
import Theorems.hex_7f.hex_03.Thm_PrivPrivSPA_average_phiWin
import Theorems.hex_aa.hex_15.Thm_PrivPrivSPA_uniform_ac_winner_signal
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.midpoint_winner_structure {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (a b : ℝ) (I : RealInfo P), P.welMax-ε ≤ a ∧ 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧
      I.IsPrivatePrivate ∧ (∀ i, I.sigMarg i = uniformIoo a b) ∧
      (∀ i, I.BidRestricted i (truthful N P.vbar i)) ∧ WinnerDominanceUniqueTop I ∧
      ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → interim (postOf I.π) s i = (secmax s + maxv s)/2 := by sorry
