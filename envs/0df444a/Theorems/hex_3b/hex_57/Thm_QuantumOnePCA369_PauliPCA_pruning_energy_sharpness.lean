-- Prove2me | Theorems.hex_3b.hex_57.Thm_QuantumOnePCA369_PauliPCA_pruning_energy_sharpness
-- name    : QuantumOnePCA369.PauliPCA.pruning_energy_sharpness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:21.698728+00:00
-- url     : https://prove2.me/theorems/3b576055-dd54-5d12-ab29-e47d1ca85f6a
-- title:
--   Sharpness of Lemma 4.2: the $t/(\lambda k)$ term is attained
-- statement:
--   The noise term $\frac{t}{\lambda k}$ in the pruning energy inequality (Lemma 4.2) is necessary, even without estimation noise ($\xi=0$).
--
--   Let $k\ge1$, $\lambda,t,a>0$ with
--
--   $$\lambda a^2<\frac tk .$$
--
--   Then there exist a nonzero vector $|v\rangle\in\mathbb C^{k+1}$ and a matrix $\nu\succeq0$ with $\mathrm{tr}\,\nu=t$ and $\langle v|v\rangle=a^2$ such that, for every orthogonal projection $\Pi$ onto a top-$k$ eigenspace of $\sigma=\lambda|v\rangle\langle v|+\nu$,
--
--   $$\|(I-\Pi)|v\rangle\|_2^2=\langle v|v\rangle=a^2 .$$
--
--   So the whole signal is pruned away. Since $a^2$ may be taken arbitrarily close to $t/(\lambda k)$, the bound $\|(I-\Pi)v\|^2\lesssim t/(\lambda k)$ of Lemma 4.2 is attained up to its constant. This is why Algorithm 4 takes $k$ of order $n\eta/(\Delta\varepsilon)$: the pruning loss per block is of order $\mathrm{tr}(\nu)/(\lambda k)$.
--
--   **Formalization Note** "Top-$k$ eigenspace projection" is the platform predicate `IsTopKProj` (orthogonal projection of rank $k$ commuting with $\sigma$, every unit vector in its range having Rayleigh quotient at least that of every unit vector in its kernel). The example is $v=a\,e_{k}$ and $\nu=\frac tk\sum_{i<k}e_ie_i^\dagger$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.2 (pruning energy inequality, p. 13): "Let $\sigma\in\mathbb C^{d\times d}$ be a matrix of the form $\sigma=\lambda|v\rangle\langle v|+\nu$, for a nonzero (possibly non-unit) vector $|v\rangle$, $\lambda>0$, and $\nu\succeq0$. Let $\hat\sigma=\sigma+\xi$ for $\xi$ Hermitian. Let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$ ... Then $\|(I-\Pi)|v\rangle\|_2^2\lesssim\frac{t}{\lambda k}+\frac{k\|\xi\|_\infty^2}{\lambda(\lambda\langle v|v\rangle+t)}$, for any $t\ge\mathrm{tr}(\nu)$." This theorem shows the first term $t/(\lambda k)$ cannot be dropped (case $\xi=0$).

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pruning_energy_sharpness :
    ∀ (k : ℕ) (lam t a : ℝ), 1 ≤ k → 0 < lam → 0 < t → 0 < a → lam * a ^ 2 < t / k → ∃ (v : Fin (k + 1) → ℂ) (ν : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), v ≠ 0 ∧ ν.PosSemidef ∧ (Matrix.trace ν).re = t ∧ normSq2 v = a ^ 2 ∧ ∀ Pj : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ, IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν) Pj k → normSq2 ((1 - Pj).mulVec v) = normSq2 v := by sorry

end QuantumOnePCA369.PauliPCA
