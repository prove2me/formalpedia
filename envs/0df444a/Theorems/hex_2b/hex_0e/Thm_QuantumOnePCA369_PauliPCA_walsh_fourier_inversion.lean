-- Prove2me | Theorems.hex_2b.hex_0e.Thm_QuantumOnePCA369_PauliPCA_walsh_fourier_inversion
-- name    : QuantumOnePCA369.PauliPCA.walsh_fourier_inversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:34:36.591166+00:00
-- url     : https://prove2.me/theorems/2b0ec31d-ddf2-5bd8-8d97-aed49520ee09
-- title:
--   Walsh–Fourier inversion on $\mathbb F_2^n$: $f(x)=\sum_z(-1)^{x\cdot z}\hat f(z)$ (Algorithm 2)
-- statement:
--   Let $f:\mathbb F_2^n\to\mathbb C^k$, and let $\hat f=\mathcal Ff$ be its normalized Walsh–Fourier transform,
--
--   $$\hat f(z)=\mathbb E_{y\sim\mathbb F_2^n}f(y)(-1)^{z\cdot y}=\frac1{2^n}\sum_{y}(-1)^{z\cdot y}f(y).$$
--
--   Then $f$ is recovered from $\hat f$ by the unnormalized inverse transform: for every $x\in\mathbb F_2^n$,
--
--   $$f(x)=\sum_{z\in\mathbb F_2^n}(-1)^{x\cdot z}\,\hat f(z).$$
--
--   In other words, $\mathcal F^{-1}g(x)=\sum_z(-1)^{x\cdot z}g(z)$ is the inverse of $\mathcal F$. Algorithm 2 uses this inverse in its last step. Together with the convolution identity $\mathcal F(u*v^\dagger)=\hat u\hat v^\dagger$, it recovers the convolution $u*v^\dagger$, and hence all projected Pauli matrices, from the pointwise products $\hat u\hat v^\dagger$.
--
--   **Formalization Note** Bit strings are `Fin n → ZMod 2`, $x\cdot z$ is the $\mathbb F_2$ dot product `x ⬝ᵥ z`, $(-1)^b$ is `(-1)^(b.val)`, and $2^n$ appears as `Fintype.card (Fin n → ZMod 2)`, matching `fourier_outer_convolution`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 Preliminaries (p. 5): "For $f,g:\mathbb F_2^n\to\mathbb C^k$ (or $\mathbb C^{k\times k}$), we take $\mathcal Ff(x):=\hat f(x):=\mathbb E_{y\sim\mathbb F_2^n}f(y)(-1)^{x\cdot y}$", and Algorithm 2, line 3 (p. 8), which applies the inverse transform $\mathcal F^{-1}$: "$\pi^{(r)}_s(x)=i^{x\cdot(A_rx+c_r)-x\cdot A_rx}\cdot2^{n-\ell}\mathcal F^{-1}(\hat u^{(r)}_s\hat v^{(r)\dagger}_s)(x)$".

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem walsh_fourier_inversion :
    ∀ {n k : ℕ} (f : (Fin n → ZMod 2) → Fin k → ℂ) (x : Fin n → ZMod 2), ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • f y) = f x := by sorry

end QuantumOnePCA369.PauliPCA
