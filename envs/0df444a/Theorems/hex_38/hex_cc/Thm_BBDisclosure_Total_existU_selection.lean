-- Prove2me | Theorems.hex_38.hex_cc.Thm_BBDisclosure_Total_existU_selection
-- name    : BBDisclosure.Total.existU_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:14.982172+00:00
-- url     : https://prove2.me/theorems/38cc971d-48dc-5507-9ae5-9a8d904cb9eb
-- title:
--   Continuous selection of second-period equilibria under uniform disclosure
-- statement:
--   Let $0<c<5/36$ be the unit disclosure cost. Under **uniform disclosure** there is a selection $x\mapsto e(x)$ of second-period equilibria such that:
--
--   1. $e(x)$ is a second-period equilibrium at first-period share $x$ for every $x\in[0,1]$, with disclosure thresholds and turf prices that are mutual best responses;
--   2. the marginal consumer's net preference in (6) at zero first-period prices,
--   $$\Psi(x)=\mathrm{LHS}_6\big(e(x),0,x\big)-\mathrm{RHS}_6\big(e(x),0,x\big),$$
--   is continuous on $(0,1)$.
--
--   At first-period prices $(p_{a1},p_{b1})$ the difference of the two sides of (6) is $\Psi(x)-p_{a1}+p_{b1}$. Continuity of $\Psi$ is what makes the share equation (6) solvable by the intermediate value theorem. This existence-and-continuity result for the second-period subgame is the first ingredient of the existence half of (9).
--
--   **Formalization Note.** The statement uses `IsStage2EqU`, `lhs6` and `rhs6` from the platform definitions `Def_BBDisclosure_Stage2_Model` and `Def_BBDisclosure_Total_Game`.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §3 (pp. 8515–8517), equations (1), (6), (8), (9); the global-deviation checks behind (9) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existU_selection (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    ∃ e : ℝ → BBDisclosure.Stage2.ProfileU,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsStage2EqU c x (e x)) ∧
      ContinuousOn (fun x => lhs6 (e x) 0 x - rhs6 (e x) 0 x) (Set.Ioo 0 1) := by sorry

end BBDisclosure.Total
