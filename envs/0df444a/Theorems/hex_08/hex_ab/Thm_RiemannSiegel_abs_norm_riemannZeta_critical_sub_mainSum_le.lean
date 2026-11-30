-- Prove2me | Theorems.hex_08.hex_ab.Thm_RiemannSiegel_abs_norm_riemannZeta_critical_sub_mainSum_le
-- name    : RiemannSiegel.abs_norm_riemannZeta_critical_sub_mainSum_le
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T16:16:51.323062+00:00
-- url     : https://prove2.me/theorems/08ab11e9-fa06-52fe-95c1-7d117378e3b1
-- title:
--   Riemann–Siegel: $|\zeta(\tfrac12+it)|=\bigl|2\sum_{n\le N}n^{-1/2}\cos(\vartheta(t)-t\log n)\bigr|+O(t^{-1/4})$
-- statement:
--   For $t>0$ let $N(t)=\lfloor\sqrt{t/2\pi}\rfloor$ and $\vartheta(t)=\frac t2\log\frac{t}{2\pi}-\frac t2-\frac\pi8$. There is a countable set $S\subset\mathbb R$ such that for every $t\ge509$ with $t\notin S$,
--
--   $$\left|\,\bigl|\zeta(\tfrac12+it)\bigr|-\Bigl|2\sum_{n=1}^{N(t)}n^{-1/2}\cos\bigl(\vartheta(t)-t\log n\bigr)\Bigr|\,\right|\le 9\,t^{-1/4}.$$
--
--   This is the Riemann–Siegel formula for $|\zeta|$ on the critical line, in the form used for mean values: the main sum plus an explicit error. It follows from the proved `RSSeam.rs_Z_C0_seam` (the formula with Gabcke's first correction $\Psi$ and remainder $\le\frac{13}{5}t^{-3/4}$), together with $|\Psi|\le2$, the phase error $|\arg\Gamma_{\mathbb R}(\tfrac12+it)-\vartheta(t)|\le1/t$, and the fact that $\Lambda(\tfrac12+it)$ is real. The set $S$ consists of the $t$ where that formula's hypotheses fail: the fractional part $p$ of $\sqrt{t/2\pi}$ is $0$, or $\cos2\pi p=0$. Being countable, $S$ does not affect integrals in $t$.
-- source:
--   Riemann–Siegel formula: E. C. Titchmarsh, The Theory of the Riemann Zeta-Function, 2nd ed., §4.16; W. Gabcke, Neue Herleitung und explizite Restabschätzung der Riemann-Siegel-Formel, Dissertation, Göttingen 1979 (first correction term $C_0=\Psi$).

import Mathlib

namespace RiemannSiegel

theorem abs_norm_riemannZeta_critical_sub_mainSum_le :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t : ℝ, 509 ≤ t → t ∉ S →
      |‖riemannZeta (1 / 2 + t * Complex.I)‖ -
        abs (2 * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * Real.pi))⌋₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.cos (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 - t * Real.log n))|
        ≤ 9 * t ^ (-(1 / 4 : ℝ)) := by sorry

end RiemannSiegel
