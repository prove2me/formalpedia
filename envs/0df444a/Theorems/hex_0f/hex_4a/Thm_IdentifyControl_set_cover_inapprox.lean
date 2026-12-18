-- Prove2me | Theorems.hex_0f.hex_4a.Thm_IdentifyControl_set_cover_inapprox
-- name    : IdentifyControl.set_cover_inapprox
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:20.799101+00:00
-- url     : https://prove2.me/theorems/0f4aa784-0706-5cb7-8ee5-cc5d9ef95802
-- title:
--   Set Cover has no $(1-\varepsilon)\ln n$-approximation unless $\mathrm P = \mathrm{NP}$
-- statement:
--   Hardness of approximating Set Cover (Dinur and Steurer).
--
--   A Set Cover instance consists of a ground set $U = \{0, \dots, n-1\}$ and a list of subsets $T_1, \dots, T_r \subseteq U$; a cover is a set of indices whose subsets together contain every point of $U$. Assume $\mathrm P \neq \mathrm{NP}$ and let $\varepsilon > 0$. Then there is no polynomial-time algorithm that approximates the minimum size of a cover within the ratio
--
--   $$
--   \rho(n) = (1 - \varepsilon) \ln n .
--   $$
--
--   That is, no polynomial-time algorithm computes, on every coverable instance with at least $n_0$ points (for some threshold $n_0$), a value $v$ with $\mathrm{OPT} \le v \le \rho(n) \cdot \mathrm{OPT}$, where $\mathrm{OPT}$ is the least size of a cover.
--
--   This is the hardness result behind the sentence "this is best possible, unless P = NP" on p. 17 of Klimm–Matuschke, where it is used to prove Theorem 6.2. The greedy algorithm achieves ratio $\ln n$, so the bound is tight.
--
--   **Formalization Note** "Approximable within $\rho$" is the published `SetCoverThreshold.SetCover.ApproximableWithin` (value form, the `CookPvsNP` machine model, instances coded as in Feige 1998). $\mathrm P \neq \mathrm{NP}$ is `IdentifyControl.PneNP`. Dinur and Steurer measure the ratio against the size $N \ge n$ of the instance. A ratio of $(1-\alpha)\ln N$ is at least $(1-\alpha)\ln n$, so their statement implies this universe-size form. Hard instances can be padded to have at least $n_0$ points.
-- source:
--   Dinur and Steurer, Analytical approach to parallel repetition, STOC 2014, arXiv:1305.1979, Corollary 1.5 (p. 3); cited as "best possible, unless P = NP" in Klimm and Matuschke, arXiv:2602.16311v1, Section 6, p. 17 (PDF 18), and used in the proof of Theorem 6.2, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance

set_option autoImplicit false

namespace IdentifyControl

theorem set_cover_inapprox (hPNP : PneNP) (ε : ℝ) (hε : 0 < ε) :
    ¬ SetCoverThreshold.SetCover.ApproximableWithin (fun n => (1 - ε) * Real.log n) := by sorry

end IdentifyControl
