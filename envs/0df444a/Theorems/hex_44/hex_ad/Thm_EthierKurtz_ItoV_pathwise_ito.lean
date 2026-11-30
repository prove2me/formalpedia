-- Prove2me | Theorems.hex_44.hex_ad.Thm_EthierKurtz_ItoV_pathwise_ito
-- name    : EthierKurtz.ItoV.pathwise_ito
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:44:40.094405+00:00
-- url     : https://prove2.me/theorems/44ad1da8-2acc-4817-9022-dfce07ae7853
-- title:
--   Pathwise change of variables along uniform partitions
-- statement:
--   Let $f:[0,\infty)\times\mathbb R^d\to\mathbb R$ have a one-sided time derivative $f_t$, coordinatewise first partial derivatives $f_{x_i}$ and coordinatewise second partial derivatives $f_{x_ix_j}=\partial_{x_j}f_{x_i}$, all jointly continuous. Let $x=x(0)+v+m$ be a path in $\mathbb R^d$ with $v$ and $m$ continuous and each coordinate of $v$ of bounded variation on $[0,t]$. Let $N_n\to\infty$, put $t_k=kt/N_n$, and write $\Delta y=y(t_{k+1})-y(t_k)$. Assume that as $n\to\infty$
--
--   1. $\sum_{k<N_n} f_{x_i}(t_k,x(t_k))\,\Delta v_i\to K_i$ and $\sum_{k<N_n} f_{x_i}(t_k,x(t_k))\,\Delta m_i\to J_i$ for every $i$,
--   2. $\sum_{k<N_n} f_{x_ix_j}(t_k,x(t_k))\,\Delta m_i\,\Delta m_j\to L_{ij}$ for all $i,j$,
--   3. $\sum_{k<N_n}(\Delta m_i)^2$ stays bounded for every $i$.
--
--   Then
--
--   $$
--   f(t,x(t))-f(0,x(0))=\int_0^t f_t(s,x(s))\,ds+\sum_i K_i+\sum_i J_i+\frac12\sum_{i,j}L_{ij}.
--   $$
--
--   This is the deterministic part of the change of variables formula: the increment of $f$ along the path is split into time and space increments; the time increments give the Riemann integral of $f_t$, and a uniform second-order Taylor expansion in space (using the symmetry of the mixed partial derivatives) leaves first-order sums, second-order sums against the martingale increments, cross terms with the finite-variation part that vanish, and a remainder controlled by the bounded quadratic sums.
-- source:
--   Ethier & Kurtz (1986), Markov Processes: Characterization and Convergence, Wiley, Ch. 5 (Stochastic Integral Equations), Sec. 2, Theorem 2.9 and its proof, printed p. 287 (https://doi.org/10.1002/9780470316658.ch5); deterministic core of the proof (telescoping and second-order Taylor expansion), in the spirit of H. Föllmer, Calcul d'Itô sans probabilités, Séminaire de Probabilités XV (1981), 143–150.

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem EthierKurtz.ItoV.pathwise_ito {d : ℕ} (f ft : ℝ≥0 → (Fin d → ℝ) → ℝ)
    (fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ) (fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hfx : ∀ i, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fx z.1 z.2 i))
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x) (ft t x) (Set.Ici 0) t.val)
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r)) (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i) (fxx t x i j) (x j))
    (x v m : ℝ≥0 → Fin d → ℝ) (hxvm : ∀ s i, x s i = x 0 i + v s i + m s i)
    (hvc : ∀ i, Continuous (fun s => v s i)) (hmc : ∀ i, Continuous (fun s => m s i))
    (t : ℝ≥0) (hvbv : ∀ i, BoundedVariationOn (fun s => v s i) (Set.Icc 0 t))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (K J : Fin d → ℝ) (L : Fin d → Fin d → ℝ)
    (hK : ∀ i, Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (v (((k : ℝ≥0) + 1) * t / N n) i - v ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (K i)))
    (hJ : ∀ i, Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (J i)))
    (hL : ∀ i j, Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      fxx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i j *
        ((m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) *
          (m (((k : ℝ≥0) + 1) * t / N n) j - m ((k : ℝ≥0) * t / N n) j))) atTop (𝓝 (L i j)))
    (hQ : ∀ i, ∃ B : ℝ, ∀ n, ∑ k ∈ Finset.range (N n),
      (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) ^ 2 ≤ B) :
    f t (x t) - f 0 (x 0) = (∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal)) +
      ∑ i, K i + ∑ i, J i + (1 / 2 : ℝ) * ∑ i, ∑ j, L i j := by sorry
