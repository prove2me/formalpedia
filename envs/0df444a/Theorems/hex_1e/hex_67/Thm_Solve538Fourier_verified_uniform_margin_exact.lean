-- Prove2me | Theorems.hex_1e.hex_67.Thm_Solve538Fourier_verified_uniform_margin_exact
-- name    : Solve538Fourier.verified_uniform_margin_exact
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:10:29.779923+00:00
-- url     : https://prove2.me/theorems/1e677f82-f335-466d-a17d-a67be18b067b
-- title:
--   Uniform positive margin in the fixed log-affine Fourier model
-- statement:
--   Use the first $N$ positive Fourier modes with rapidity
--   $\eta=\log 2$. Put $F(z)=(\sin(z/32)/(z/32))^8$ and
--   $G(n)=\frac{1+in}{2}e^{-i\eta n}F(n-i)$ for $n\ge1$.
--   The two displacements are $a_n=i(3/100)\sqrt n F(n)$ and
--   $b_n=i(3/1000)\sqrt n \overline{G(n)}$.
--
--   For an occupation vector $k$, let $E(k)=\sum_{n=1}^N n k_n$ and write
--   $\psi_a(k)=(\langle k|a\rangle-\langle k|-a\rangle)/(2i)$ for the difference of the
--   normalized coherent-state amplitudes. The mixed overlaps and clock moments are
--   $$
--   M_j(N)=\sum_k\overline{\psi_b(k)}e^{ij\eta E(k)}\psi_a(k),\qquad
--   Q_a(N)=\sum_{k:\,E(k)>16}|\psi_a(k)|^2|e^{i\eta E(k)}-1|.
--   $$
--   Define $Q_b(N)$ by replacing $a$ with $b$. The margin is
--   $\Delta_N=|\operatorname{Im}(M_1(N)-M_0(N))|-\sqrt{Q_a(N)Q_b(N)}$.
--   The infinite-mode margin uses the infinite intensity and correlation series
--   for the overlaps and the limits of the two clock moments.
--
--   For every integer $N\ge160$ and for the infinite-mode limit,
--   $$
--   \Delta_N\ge \frac{266483}{15625000}=0.017054912,\qquad
--   \Delta_\infty\ge \frac{266483}{15625000}.
--   $$
-- source:
--   Solve 5.38, fixed one-polarization log-affine Fourier certificate.

import Definitions.hex_bc.hex_c7.Def_Solve538FourierMarginModel

theorem Solve538Fourier.verified_uniform_margin_exact :
    (∀ N : ℕ, 160 ≤ N →
        (266483 : ℝ) / 15625000 ≤ Solve538Fourier.fixedMargin N) ∧
      (266483 : ℝ) / 15625000 ≤ Solve538Fourier.fixedMarginInfinity := by sorry
