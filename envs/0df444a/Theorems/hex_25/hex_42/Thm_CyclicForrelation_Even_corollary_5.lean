-- Prove2me | Theorems.hex_25.hex_42.Thm_CyclicForrelation_Even_corollary_5
-- name    : CyclicForrelation.Even.corollary_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:08.754715+00:00
-- url     : https://prove2.me/theorems/254288a2-e4b8-53fd-887b-7aacaac5c5c5
-- title:
--   Corollary 5: $R^{\mathrm{na}}_\varepsilon(T_{2m})\ge\frac m{48}N^{1-1/m}$
-- statement:
--   Let $N=2^n$, $m\ge2$ and $0<\varepsilon<1$. The least worst-case cost of a nonadaptive randomized algorithm that estimates the even cyclic trace $T_{2m}$ to additive error $\varepsilon$ with success probability $2/3$ on every input satisfies
--   $$R^{\mathrm{na}}_\varepsilon(T_{2m})\ \ge\ \frac m{48}\,N^{1-1/m}.$$
--
--   For fixed $k=2m\ge4$ and constant accuracy this is Corollary 5: $R^{\mathrm{na}}_\varepsilon(T_k)=\Omega(mN^{1-1/m})=\Omega_k(N^{1-2/k})$, the constant-error form of Theorem 4.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 13, Corollary 5, Eq. (19).

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even

/-- Corollary 5: for every k = 2m ≥ 4 and accuracy 0 < ε < 1, R^na_ε(T_{2m}) ≥ (m/48) N^(1-1/m). -/
theorem corollary_5 (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (m : ℝ) / 48 * (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤
      (nonadaptiveComplexity n (2 * m) ε : ℝ) := by sorry

end CyclicForrelation.Even
