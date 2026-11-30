-- Prove2me | Theorems.hex_0d.hex_90.Thm_QuantumOnePCA369_PauliPCA_algorithm4_deterministic
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_deterministic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:49:04.223054+00:00
-- url     : https://prove2.me/theorems/0d90da62-6305-5f8f-b6cd-92cd46e282ae
-- title:
--   Deterministic error bound for one run of Algorithm 4
-- statement:
--   There is a universal constant $C_0$ such that the following holds for **every** run of Algorithm 4 (every randomness $r$ and every outcome tuple $y$), with arbitrary parameters $k, M\in\mathbb N$, $p,\delta_L\in\mathbb R$ and any exact eigensolver.
--
--   Let $n\ge1$ and let $\rho$ be an $n$-qubit density matrix with a unit eigenvector $\psi$, $\rho\psi=\lambda\psi$, such that $\langle w|\rho|w\rangle\le(\lambda-\Delta)\|w\|^2$ for all $w\perp\psi$, where $\Delta>0$. Assume $n\le k$ and $0<p\le1$. For the stage $j$ (layer $\ell=n-j-1$) let $\tau_j$ be the normalized squared estimation error
--   $$\tau_j=\sum_{s:\ \operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)\ge p/2^\ell}\frac{\|\xi_s\|_\infty^2}{\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)},\qquad \xi_s=\hat\rho_s-\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s .$$
--   Then the output $\hat\psi$ of the run satisfies
--   $$1-|\langle\hat\psi|\psi\rangle|^2\ \le\ C_0\Big(\frac{np}{\Delta}+\frac{n(1-\lambda)}{\Delta k}+\frac{k}{\Delta}\sum_{\text{pruning layers}}\tau_j+\frac{\tau_{\mathrm{final}}}{\Delta^2}\Big),$$
--   where the pruning layers are the stages $j<n-1$ with $k<2^{j+1}$ (lines 10–12) and $\tau_{\mathrm{final}}$ belongs to the last stage (line 14).
--
--   This is the deterministic half of the proof of Lemma 4.3: the energy recursion (5)–(7), the pruning bound of Lemma 4.2 at every pruning layer, and the projected Davis–Kahan bound of Lemma 4.1 at the root. The factor $(1+c/k)^{n}$ of the source is absorbed in $C_0$ because $k\ge n$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 15–17): the chain from equations (5)–(7) through Lemmas 4.1 and 4.2 up to the display before 'By Lemma 3.7 and conditioning'

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_deterministic :
    ∃ C₀ : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ)
      (lam Δ : ℝ) (k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n),
      1 ≤ n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ →
      (∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) →
      0 < Δ → n ≤ k → 0 < p → p ≤ 1 →
      1 - Complex.normSq (braket (alg4Final ch n k M p δL rnd out).val.toVec ψ) ≤
        C₀ * (n * p / Δ + n * (1 - lam) / (Δ * k) +
          ∑ j : Fin n, (if j.val + 1 = n then alg4Tau ch n k M p δL rnd out ρ j.val j.isLt / Δ ^ 2
            else if k < 2 ^ (j.val + 1) then
              k / Δ * alg4Tau ch n k M p δL rnd out ρ j.val j.isLt else 0)) := by sorry

end QuantumOnePCA369.PauliPCA
