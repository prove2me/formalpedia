-- Prove2me | Theorems.hex_3d.hex_be.Thm_BBDisclosure_Total_existB_devA
-- name    : BBDisclosure.Total.existB_devA
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:20:17.209832+00:00
-- url     : https://prove2.me/theorems/3dbe6035-d02b-53aa-a808-623503a04afe
-- title:
--   No profitable first-period deviation for firm A under BBD
-- statement:
--   Let $0<c<5/36$ and let $p^*_B$ be the symmetric BBD equilibrium price of (17),
--   $$p^*_B=\tfrac43-\frac{c(5+54c)}{3\sqrt{1+12c}}+\frac{c(5+162c)}{3\sqrt{1+108c}}.$$
--   Fix a first-period share $x\in(0,1)$, a second-period BBD equilibrium $e$ at $x$, and a second-period BBD equilibrium $e'$ at $\tfrac12$. Let $\Psi(x)=\mathrm{LHS}_{15}(e,0,x)-\mathrm{RHS}_{15}(e,0,x)$. If B charges $p^*_B$, then A's first-period price that makes $x$ the marginal consumer is $p_{a1}=p^*_B+\Psi(x)$. If this price is nonnegative, then
--   $$\big(p^*_B+\Psi(x)\big)\,x+\mathbb E[\pi_{a2}](x,e)\;\le\;\tfrac12\,p^*_B+\mathbb E[\pi_{a2}]\big(\tfrac12,e'\big).$$
--
--   So no first-period deviation of firm A that leads to an interior share is profitable under BBD. This is the global no-deviation condition for firm A behind (17).
--
--   **Formalization Note.** $\mathbb E[\pi_{a2}]$ is `exAnteA_BBD`, A's ex ante second-period profit (10) including disclosure costs.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §4 (pp. 8517–8519), equations (10), (15), (8), (17); the global-deviation checks behind (17) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existB_devA (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (e e' : BBDisclosure.Stage2.ProfileBBD) (he : BBDisclosure.Stage2.IsStage2EqBBD c x e)
    (he' : BBDisclosure.Stage2.IsStage2EqBBD c (1 / 2) e')
    (hp : 0 ≤ (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) + (lhs15 e 0 x - rhs15 e 0 x)) :
    ((4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) + (lhs15 e 0 x - rhs15 e 0 x)) * x
        + BBDisclosure.Stage2.exAnteA_BBD c x e ≤
      (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) * (1 / 2)
        + BBDisclosure.Stage2.exAnteA_BBD c (1 / 2) e' := by sorry

end BBDisclosure.Total
