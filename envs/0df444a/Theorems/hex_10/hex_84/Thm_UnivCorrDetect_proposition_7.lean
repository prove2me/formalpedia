-- Prove2me | Theorems.hex_10.hex_84.Thm_UnivCorrDetect_proposition_7
-- name    : UnivCorrDetect.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:33.581725+00:00
-- url     : https://prove2.me/theorems/1084800d-4d08-5d8d-b4e7-40596e913f60
-- title:
--   Proposition 7 — universal correlation detector for classical–quantum states (corrected: type-I prefactor $1/\mathrm{poly}(n)\to C(n+1)^k$)
-- statement:
--   Let $\mathcal X$ be a finite alphabet and $B$ a finite-dimensional system ($d=\dim\mathcal H_B$). There are constants $C$ and $k$, depending only on $\mathcal X$ and $B$, such that for every $a>0$ there is a sequence of tests $0\le P^n(a)\le I$ on $(\mathcal X\times B)^{\otimes n}$, depending only on $a$ and $n$, with the following property. For every cq state $\rho_{XB}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_B$, every $t\in(0,1)$ and every $n$,
--   $$\operatorname{Tr}[\rho_{XB}^{\otimes n}(I-P^n(a))]\le C(n+1)^k\,2^{nt(a-\overline I^{\downarrow}_{1-t}(X:B)_\rho)},\qquad \operatorname{Tr}[(\rho_X^{\otimes n}\otimes\rho_B^{\otimes n})P^n(a)]\le C(n+1)^k\,2^{-na},$$
--   with $\overline I^{\downarrow}_\alpha(X:B)_\rho=\inf_{\sigma_B}\overline D_\alpha(\rho_{XB}\|\rho_X\otimes\sigma_B)$ (Eq. (7)). The same test works for every state and every $t$.
--
--   Differences from the source:
--   - correction: Tr[ρ_XB^{⊗n}(I − P^n(a))] ≤ (1/poly(n)) 2^{nt(a − Ī↓_{1−t}(X:B)_ρ)} → ≤ C (n+1)^k 2^{nt(a − Ī↓_{1−t}(X:B)_ρ)}; reason: the proof obtains the type-I bound from ρ ≤ poly(n)·σ (Eq. (23)), which yields a factor poly(n)^t ≥ 1, never 1/poly(n). Counterexample to the print: take |X| = 1, so ρ_X^{⊗n}⊗ρ_B^{⊗n} = ρ_XB^{⊗n} and Ī↓ = 0. Then type I + type II = 1 for every test, while letting t → 0 the printed bounds force type I ≤ 1/poly(n) and type II ≤ poly(n)2^{−na}, whose sum is below 1 for large n for every polynomial with poly(n) → ∞. With the proof's poly(n) = (n+1)^{|X|(d+2)(d−1)/2}, already n = 1, d = 2, a = 1, t = 1/2 fails for the proof's test (P^1(a) = 0, type I = 1 > 2^{1/2}/4). The applications (Eqs. (69), (92), (113), (139)) need only a polynomial factor
--   - reading: poly(n) in both bounds → one factor C(n+1)^k, with C, k chosen before a and the state (depending only on X and B); reason: the proof's poly(n) = (n+1)^{|X|(d+2)(d−1)/2} depends only on |X| and d, not on ρ_XB, a or t
--   - reading: a test P^n(a) depending on a → a sequence n ↦ P^n(a) chosen before the state and t, depending only on a, n and the systems; reason: Eq. (40) defines the test from a and n only; the statement says the bounds hold for any cq state and any t
--   - encoding: 2^{nt(a − Ī↓)} with Ī↓ ∈ (−∞, +∞] → the bound for every real y ≤ Ī↓ (EReal), with 2^{nt(a−y)}; reason: equivalent to the bound at Ī↓ itself with 2^{−∞} = 0
--   - encoding: ρ_X^{⊗n} ⊗ ρ_B^{⊗n} on X^n B^n → (ρ_X ⊗ ρ_B)^{⊗n} on (X × B)^n; reason: the same operator after reordering registers, the layout of ρ_XB^{⊗n}
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Proposition 7, p. 7

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_72.hex_5f.Def_UnivCorrDetect_PetzRenyi

open scoped Kronecker

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Proposition 7, p. 7 (corrected: type-I prefactor `1/poly(n)` →
`C (n+1)^k`). Universal correlation detector for classical–quantum states: for a finite alphabet
`X` and a finite system `B` there are constants `C`, `k` (depending only on `X` and `B`) such that
for every `a > 0` there is a sequence of tests `P^n(a)` on `(X × B)^{⊗n}` (depending only on `a`
and `n`) with, for every cq state `ρ_{XB} = Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_B`, every `t ∈ (0,1)` and every
`n`,
`Tr[ρ_{XB}^{⊗n}(I − P^n(a))] ≤ C (n+1)^k 2^{nt(a − Ī↓_{1−t}(X:B)_ρ)}` and
`Tr[(ρ_X^{⊗n} ⊗ ρ_B^{⊗n}) P^n(a)] ≤ C (n+1)^k 2^{−na}`.
The type-I bound is written for every real `y ≤ Ī↓_{1−t}(X:B)_ρ`, which is the bound at `Ī↓`
itself (with `2^{−∞} = 0`). -/
theorem proposition_7 (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] :
    ∃ (C : ℝ) (k : ℕ), ∀ a : ℝ, 0 < a →
      ∃ P : (n : ℕ) → Matrix (Fin n → X × B) (Fin n → X × B) ℂ, (∀ n, IsTest (P n)) ∧
        ∀ (p : X → ℝ) (ρs : X → Matrix B B ℂ), IsProbVec p →
          (∀ x, QAlgorithms.IsDensityMatrix (ρs x)) →
          ∀ t : ℝ, 0 < t → t < 1 → ∀ n : ℕ,
            (∀ y : ℝ, (y : EReal) ≤ petzRenyiMI (1 - t) (cqState p ρs) →
              (tensorPow (cqState p ρs) n * (1 - P n)).trace.re ≤
                C * ((n : ℝ) + 1) ^ k * (2 : ℝ) ^ ((n : ℝ) * t * (a - y))) ∧
            (tensorPow (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ
                QAlgorithms.traceLeft (cqState p ρs)) n * P n).trace.re ≤
              C * ((n : ℝ) + 1) ^ k * (2 : ℝ) ^ (-((n : ℝ) * a)) := by sorry

end UnivCorrDetect
