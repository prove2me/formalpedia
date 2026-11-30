-- Prove2me | Theorems.hex_2e.hex_fd.Thm_RecGaussColoring_Main_DN_params_exist
-- name    : RecGaussColoring.Main.DN.params_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:26.140462+00:00
-- url     : https://prove2.me/theorems/2efd16d5-7f1f-4054-abd9-7edefe6af55a
-- title:
--   Integer parameters realizing the exponents $\theta^\prime$ and $1-2\theta^\prime$
-- statement:
--   Let $0<\theta'<\theta$, $\theta'<\tfrac12$ and $\eta>0$. There are natural numbers $Q,a_{\mathrm{out}},a_\Psi,n_0$ such that for all $n\ge n_0$, with $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ (integer $Q$-th roots),
--   $$1\le\Psi,\quad 2n\le kk^2\Psi,\quad n^{\theta'}\le kk\le\min\{n^{\theta'+\eta},n^{\theta}\},\quad n^{1-2\theta'-2\eta}\le\Psi\le n^{1-2\theta'} .$$
--
--   This fixes the integer thresholds of the algorithm so that the multichromatic test is conclusive and the progress target stays below $n^\theta$.
-- source:
--   Elementary; parameter choice for Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Theorem 1 in fixed-gap form

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem params_exist (θ θ' η : ℝ) (hθ' : 0 < θ') (hθθ : θ' < θ) (hθ1 : θ' < 1 / 2) (hη : 0 < η) :
    ∃ Q aOut aPsi n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 ≤ iroot (n ^ aPsi) Q ∧ 2 * n ≤ iroot (n ^ aOut) Q ^ 2 * iroot (n ^ aPsi) Q ∧
      (n : ℝ) ^ θ' ≤ (iroot (n ^ aOut) Q : ℝ) ∧ (iroot (n ^ aOut) Q : ℝ) ≤ (n : ℝ) ^ (θ' + η) ∧
      (iroot (n ^ aOut) Q : ℝ) ≤ (n : ℝ) ^ θ ∧
      (n : ℝ) ^ (1 - 2 * θ' - 2 * η) ≤ (iroot (n ^ aPsi) Q : ℝ) ∧
      (iroot (n ^ aPsi) Q : ℝ) ≤ (n : ℝ) ^ (1 - 2 * θ') := by sorry

end RecGaussColoring.Main.DN
