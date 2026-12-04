-- Prove2me | Theorems.hex_0e.hex_60.Thm_HoltzRH_choice_of_d
-- name    : HoltzRH.choice_of_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-04T13:08:11.499417+00:00
-- url     : https://prove2.me/theorems/0e607400-b7cf-5174-bd5b-dfbc986e933f
-- title:
--   Holtz Lemma 3.1: choice of the prime d
-- statement:
--   **Lemma 3.1 (choice of $d$).** Let $\rho$ be a complex number with $\tfrac12 < \operatorname{Re}\rho < 1$. Then there are $\delta > 0$ and $C$ such that for every $Z \ge 1$, the number of admissible primes $d \in (Z, 2Z]$ (primes $d \equiv 9239 \pmod{18480}$) for which some twisted $L$-function vanishes at a bad point is at most $C Z^{1-\delta}$:
--   $$\#\Bigl\{ d \in (Z, 2Z] \text{ admissible} : \exists\, \psi \bmod Q,\ \exists\, s \in \{\rho\} \cup [\operatorname{Re}\rho, 1],\ L(s, \psi\chi_d) = 0 \Bigr\} \le C\, Z^{1-\delta}.$$
--   Here $Q = 18480$, $\psi$ ranges over Dirichlet characters mod $Q$, $\chi_d$ is the Legendre symbol mod $d$, and $\psi\chi_d$ is the product character mod $Qd$ (`GRHLean.quadTwist`).
-- source:
--   O. Holtz, The Riemann Hypothesis for humans, arXiv:2612.03144, https://arxiv.org/abs/2612.03144, Lemma 3.1 (via Heath-Brown's large sieve for quadratic characters)

import Definitions.hex_bb.hex_cc.Def_HoltzRH

namespace HoltzRH
theorem choice_of_d (ρ : ℂ) (h₁ : 1 / 2 < ρ.re) (h₂ : ρ.re < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ Z : ℝ, 1 ≤ Z →
      ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
        ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
          (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0}.ncard : ℝ)
        ≤ C * Z ^ (1 - δ) := by
  sorry
end HoltzRH
