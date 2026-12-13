-- Prove2me | Theorems.hex_3f.hex_46.Thm_TCS500_Atlas_TCS6634_Candidate
-- name    : TCS500.Atlas.TCS6634.Candidate
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-13T02:32:15.039365+00:00
-- url     : https://prove2.me/theorems/3f460ffd-ee2e-5edf-95f2-362d9a374418
-- title:
--   Optimal randomized metric distortion is within $0.01$ of $2.12$ (TCS500 #342)
-- statement:
--   A rule maps every finite profile of complete rankings of candidates to a probability distribution over the candidates. For every nonempty finite electorate, nonempty finite candidate set and pseudometric consistent with those rankings, compare the expected sum of voter distances to the chosen candidate with the sum for each fixed candidate. Let $D^\star$ be the infimum of all $D\ge1$ for which a single rule bounds the former by $D$ times the latter for every such instance. Prove
--   $$
--   \left|\frac{53}{25}-D^\star\right|\le \frac{1}{100}.
--   $$
--   The proposed value $53/25=2.12$ is an approximation. The target permits coincident points and still requires the inequality when the comparison cost is zero.
--
--   [Formal answer criterion](https://prove2.me/theorems/13b281ad-4daa-5d0c-850d-b01570689f4b) · [TCS500 problem](https://vaclavrozhon.github.io/atlas/#TCS-6634)
-- source:
--   TCS-6634, https://vaclavrozhon.github.io/atlas/#TCS-6634. https://arxiv.org/abs/2609.08259v2 and https://arxiv.org/abs/2111.03694

import Definitions.hex_13.hex_b2.Def_TCS500_Check_6634

theorem TCS500.Atlas.TCS6634.Candidate : TCS500_Check_6634 (53 / 25 : ℝ) := by sorry
