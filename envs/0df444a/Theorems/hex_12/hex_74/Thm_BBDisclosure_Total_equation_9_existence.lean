-- Prove2me | Theorems.hex_12.hex_74.Thm_BBDisclosure_Total_equation_9_existence
-- name    : BBDisclosure.Total.equation_9_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:03:30.671728+00:00
-- url     : https://prove2.me/theorems/127492ed-6cb5-5e71-a3ae-64e1e82e80c1
-- title:
--   Existence of a symmetric SPE under uniform disclosure (eq. (9))
-- statement:
--   Let $0<c<5/36$, where $c$ is the per-unit cost of quality disclosure. In the two-period Hotelling game with **uniform disclosure**, a symmetric subgame-perfect equilibrium exists.
--
--   Concretely, there is a full strategy profile consisting of
--
--   1. a second-period equilibrium (disclosure thresholds and prices for both firms) at **every** first-period share $x\in[0,1]$, and
--   2. a first-period share function $x(p_{a1},p_{b1})$ solving the consumers' indifference condition (6) at every pair of nonnegative first-period prices,
--
--   together with a common first-period price $p^*$ such that neither firm can gain by deviating to any nonnegative first-period price, given the continuation play.
--
--   This is the existence half of equation (9): combined with the uniqueness half (every symmetric equilibrium has $p^*=\tfrac23\big(2-c+\tfrac{c}{\sqrt{1+27c}}\big)$ and share $\tfrac12$), it yields (9).
--
--   **Formalization Note.** The statement is `∃ s : SPE_U, IsSymSPE_U c s` with the platform definitions `Def_BBDisclosure_Total_Game` and `Def_BBDisclosure_Total_Stage2`; deviations range over all nonnegative first-period prices, including those that move the share out of the region of (5).
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, p. 8517, equation (9) (existence of the symmetric equilibrium it describes; global deviations checked in the paper's Online Appendix)

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem equation_9_existence (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    ∃ s : SPE_U, IsSymSPE_U c s := by sorry

end BBDisclosure.Total
