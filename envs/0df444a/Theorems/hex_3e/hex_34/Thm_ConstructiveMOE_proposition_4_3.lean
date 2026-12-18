-- Prove2me | Theorems.hex_3e.hex_34.Thm_ConstructiveMOE_proposition_4_3
-- name    : ConstructiveMOE.proposition_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:30.8662+00:00
-- url     : https://prove2.me/theorems/3e34dc94-f576-58b0-a235-38a1f2f0a7a2
-- title:
--   Proposition 4.3 — small $H_{\min}(\Phi\otimes\Phi)$: $\langle\Omega_k|\sigma_{12}|\Omega_k\rangle\ge\tau_d(F^2)^2/k$ and $H(\sigma_{12})\le2\log k-(c_1\log k-1)/k$
-- statement:
--   Section 3 parameters: $k=2^s$ ($s\ge1$), an integer $m\ge1$, an integer $\eta>\sqrt{k(k-1)}$, $L>3$. For $s\in\mathbb N$ let $|\Omega_s\rangle=s^{-1/2}\sum_{j=1}^s|j\rangle\otimes|j\rangle$, and let $\sigma_{12}:=(\Phi\otimes\Phi)(|\Omega_d\rangle\langle\Omega_d|)$. Then
--   $$\langle\Omega_k|\sigma_{12}|\Omega_k\rangle\ge\frac{\tau_d(F^2)^2}k.$$
--   Additionally, if $\tau_d(F^2)^2\ge c_1$ and $1/k\le c_1\le1$, then
--   $$H(\sigma_{12})\le2\log k-\frac{c_1\log k-1}k.$$
--
--   Differences from the source:
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{q\in\{-\eta,\dots,\eta\}^r\setminus\{0\}}(T_{A_q}/L)^{2m}$ (3.13) → the sum runs over the integer coordinate vectors $q$ (two $q$ with the same net point $A_q$ each contribute), as printed; reason: follows the display (3.13) literally; the trace bound (3.14) counts $(2\eta+1)^r$ terms, which matches a sum over $q$
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
--   - encoding: $|\Omega_d\rangle=d^{-1/2}\sum_{j=1}^d|j\rangle\otimes|j\rangle$ in the standard basis → the standard basis of $\ell^2(G)\cong\mathbb C^G$ is the group-element basis $\{|g\rangle\}$; reason: the input space of $\Phi$ is $\ell^2(G)$, whose standard basis is indexed by $G$ (the basis in which $U_j$ and $F$ are real)
--   - reading: (4.9) printed as $2\log k-\frac{c_1\log k-1}{k}$ (layout: "2 log k − c1 log k − 1 over k") → $2\log k-(c_1\log k-1)/k$; reason: the end of the proof, (4.14), reads $\le2\log k-\frac{c_1}k\log k+\frac1k$
--   - encoding: the real numbers $\langle\Omega_k|\sigma_{12}|\Omega_k\rangle$ and $\tau_d(F^2)$ → real parts of the complex values; reason: both are real ($\sigma_{12}$ and $F^2$ are hermitian)
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Proposition 4.3, p. 9

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix

namespace ConstructiveMOE

/-- **Proposition 4.3** (small `H_min(Φ ⊗ Φ)`), Shou–Gorshkov, arXiv:2609.23946v2, p. 9. Section 3
parameters: `k = 2^s` (`s ≥ 1`), an integer `m ≥ 1`, an integer `η > √(k(k − 1))`, `L > 3`. Let
`σ₁₂ := (Φ ⊗ Φ)(|Ω_d⟩⟨Ω_d|)` with `|Ω_s⟩ = s^{−1/2} Σ_j |j⟩ ⊗ |j⟩` (on `C^G ⊗ C^G` in the
group-element basis, and on `C^k ⊗ C^k`). Then `⟨Ω_k|σ₁₂|Ω_k⟩ ≥ τ_d(F²)²/k` (4.8); and if
`τ_d(F²)² ≥ c₁` and `1/k ≤ c₁ ≤ 1`, then `H(σ₁₂) ≤ 2 log k − (c₁ log k − 1)/k` (4.9). -/
theorem proposition_4_3 (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s)
    (hm : 1 ≤ m) (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    (ntr (Fdamp k m η L * Fdamp k m η L)).re ^ 2 / k ≤
        (star (bellVec (Fin k)) ⬝ᵥ
          (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ
            bellVec (Fin k))).re ∧
    ∀ c1 : ℝ, c1 ≤ (ntr (Fdamp k m η L * Fdamp k m η L)).re ^ 2 → 1 / (k : ℝ) ≤ c1 → c1 ≤ 1 →
      vonNeumann (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m)))) ≤
        2 * Real.log k - (c1 * Real.log k - 1) / k := by sorry

end ConstructiveMOE
