-- Prove2me | Theorems.hex_27.hex_fe.Thm_SignOpNorm_thm1_k1_test_functions
-- name    : SignOpNorm.thm1_k1_test_functions
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:35:32.45267+00:00
-- url     : https://prove2.me/theorems/27feb17d-2b26-5fd3-b8ec-fb740b84f644
-- title:
--   Theorem 1, case $k=1$ (L): $J(f_\varepsilon)\ge M-2\varepsilon$ with $N_1(f_\varepsilon)\le1$
-- statement:
--   Let $0<\varepsilon\le\tfrac14$, $\varphi_\varepsilon(t)=b_0\max(0,\min(1,(c_0-|t|)/\varepsilon))$ and $f_\varepsilon(x)=\int_0^x\varphi_\varepsilon(t)\,dt$, where $b_0=1/\sqrt3$, $c_0=\sqrt3-1$, $a_0=b_0c_0$, $M=4-2\sqrt3$. Then:
--
--   1. $f_\varepsilon\in C^1(I)$ with $f_\varepsilon'=\varphi_\varepsilon$ on $I$, and $f_\varepsilon$ is odd;
--   2. $|f_\varepsilon'|\le b_0$ and $|f_\varepsilon|\le a_0$ on $I$, so $0<N_1(f_\varepsilon)\le a_0+b_0=1$;
--   3. $$J(f_\varepsilon)\ \ge\ M-2b_0\varepsilon\ \ge\ M-2\varepsilon\ >\ 0;$$
--   4. consequently $|J(f_\varepsilon)|\ge(M-2\varepsilon)\,N_1(f_\varepsilon)$.
--
--   These smoothed versions of the Lipschitz extremizer show that the constant $M$ for $k=1$ cannot be lowered.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Proof of Theorem 1, case k=1, part (L), items (i)-(iv)

import Definitions.hex_62.hex_87.Def_SignOpNorm_TestFunctions
open SignOpNorm

namespace SignOpNorm

theorem thm1_k1_test_functions (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    IsCk 1 (fEps ε) ∧ (∀ x ∈ I, iderivI 1 (fEps ε) x = phiEps ε x) ∧
    (∀ x : ℝ, fEps ε (-x) = -fEps ε x) ∧
    (∀ x ∈ I, |iderivI 1 (fEps ε) x| ≤ b0) ∧ (∀ x ∈ I, |fEps ε x| ≤ a0) ∧
    0 < normCk 1 (fEps ε) ∧ normCk 1 (fEps ε) ≤ 1 ∧
    M - 2 * b0 * ε ≤ J (fEps ε) ∧ M - 2 * ε ≤ J (fEps ε) ∧ 0 < J (fEps ε) ∧
    (M - 2 * ε) * normCk 1 (fEps ε) ≤ |J (fEps ε)| := by sorry

end SignOpNorm
