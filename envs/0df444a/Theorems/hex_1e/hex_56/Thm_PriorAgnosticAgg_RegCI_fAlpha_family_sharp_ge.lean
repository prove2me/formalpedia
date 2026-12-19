-- Prove2me | Theorems.hex_1e.hex_56.Thm_PriorAgnosticAgg_RegCI_fAlpha_family_sharp_ge
-- name    : PriorAgnosticAgg.RegCI_fAlpha_family_sharp_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:16.087793+00:00
-- url     : https://prove2.me/theorems/1e561acb-7530-5e31-a6e8-b6361e7497b8
-- title:
--   $\inf_{\alpha\in[0,1]}R_{\mathrm{CI}}(f_\alpha)\ge0.02551$
-- statement:
--   **Theorem 3.2's aggregator is optimal in the log-odds family up to $2\cdot10^{-6}$.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, and let $R_{\mathrm{CI}}(f)$ be its worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$, and all conditionally independent information structures (Section 2). Then
--   $$\inf_{\alpha\in[0,1]}R_{\mathrm{CI}}(f_\alpha)\ \ge\ \frac{2551}{100000}=0.02551 .$$
--
--   Theorem 3.2 shows $R_{\mathrm{CI}}(f_{0.585})\le0.025512$, and Figure 1 identifies $\alpha\approx0.585$ numerically as the best parameter. Together with this bound, the optimal worst-case regret within the family lies in $[0.02551,\,0.025512]$, so the paper's choice is optimal to within $2\cdot10^{-6}$. This strengthens the earlier bound $0.02525$.
--
--   The family stays at least $0.02551-\tfrac{31}{1326}\approx2.1\cdot10^{-3}$ above the universal lower bound of Theorem 3.4.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Theorem 3.2 and the worst-case configuration reported in its proof, Figure 1

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_fAlpha_family_sharp_ge :
    (((2551/100000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) := by sorry
end PriorAgnosticAgg
