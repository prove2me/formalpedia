-- Prove2me | Theorems.hex_1e.hex_16.Thm_QuantumOnePCA369_PauliPCA_clip_loewner_bounds
-- name    : QuantumOnePCA369.PauliPCA.clip_loewner_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:00.305608+00:00
-- url     : https://prove2.me/theorems/1e16fae7-d15b-5a0c-8636-9bbd132697d6
-- title:
--   Clipping bias $-X^2/\mu\preceq X-\mathrm{clip}_\mu(X)\preceq X^2/\mu$ (proof of Lemma 3.2)
-- statement:
--   For $\mu>0$ let $\operatorname{clip}_\mu(x)=\min\{\mu,\max\{x,-\mu\}\}$ be the scalar clipping map, and extend it spectrally to Hermitian matrices. Then for every Hermitian $d\times d$ matrix $X$, in the Loewner order,
--   $$-\frac{X^2}{\mu}\ \preceq\ X-\operatorname{clip}_\mu(X)\ \preceq\ \frac{X^2}{\mu}.$$
--
--   This is the first estimate in the proof of Lemma 3.2 (Lepskii's method). It controls the bias introduced by clipping each sample spectrum at level $\mu_i$: $\|\mathbb EX-\mathbb E\operatorname{clip}_{\mu_i}(X)\|_\infty\le\|\mathbb EX^2\|_\infty/\mu_i\le\beta^2/\mu_i$.
--
--   **Formalization Note** The spectral extension is Mathlib's continuous functional calculus `cfc (clip μ) X`. The Loewner order on matrices is `≤` under `open scoped MatrixOrder`, and `clip` is the platform definition from Algorithm 1.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 7): "First note that for any indices $i,m$, $-\frac{X_{i,m}^2}{\mu_i}\preceq X_{i,m}-\operatorname{clip}_{\mu_i}(X_{i,m})\preceq\frac{X_{i,m}^2}{\mu_i}$."

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii

open scoped Matrix.Norms.L2Operator MatrixOrder

namespace QuantumOnePCA369.PauliPCA

theorem clip_loewner_bounds :
    ∀ {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → ∀ μ : ℝ, 0 < μ →
      -((1 / μ) • (X * X)) ≤ X - cfc (clip μ) X ∧ X - cfc (clip μ) X ≤ (1 / μ) • (X * X) := by sorry

end QuantumOnePCA369.PauliPCA
