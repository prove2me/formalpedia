-- Prove2me | Theorems.hex_17.hex_3c.Thm_QTimeLock_eq_2
-- name    : QTimeLock.eq_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:07.44048+00:00
-- url     : https://prove2.me/theorems/173c6a9b-cda4-5378-b616-48059d654ac3
-- title:
--   Eq. (2) — BB84 code overlaps $|\langle x|U_c^\dagger U_{c'}|x'\rangle|\le 2^{-t/2}\le 2^{-d/2}$
-- statement:
--   Let $C$ be an $[n,k,d]$-code and $U_c=\bigotimes_i H^{c_i}$ (Definition 2.6).
--
--   1. If distinct codewords $c,c'\in C$ differ in $t$ positions, then for all $x,x'\in\{0,1\}^n$,
--   $$|\langle x|U_c^\dagger U_{c'}|x'\rangle|\ \le\ 2^{-t/2}\ \le\ 2^{-d/2}.$$
--   2. For the same codeword $c$, distinct computational-basis labels give orthogonal states: $\langle x|U_c^\dagger U_c|x'\rangle=0$ for $x\neq x'$.
--   3. Consequently, for any two distinct pairs $(c,x)\neq(c',x')$ with $c,c'\in C$, $|\langle x|U_c^\dagger U_{c'}|x'\rangle|\le 2^{-d/2}$: the family satisfies the overlap condition of Lemma 5.3 with $\varepsilon=2^{-d/2}$.
--
--   This is the source of the parameter $\varepsilon=2^{-\lambda/2}$ in the security proof.
--
--   Differences from the source:
--   - reading: the family {U_{C(a)}} satisfies the overlap condition of 'Theorem 5.3' with ε = 2^{−d/2} → clause 3, stated for codeword–label pairs (c, x) ≠ (c', x') in C × {0,1}^n; reason: 'Theorem 5.3' is Lemma 5.3 (the paper prints every environment as Theorem); a ↦ C(a) is a bijection onto C, so pairs (a, x) and (C(a), x) correspond
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 10, Section 2.3, Equation (2)

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QTimeLock

/-- **Equation (2)** (arXiv:2609.38894v1, Section 2.3, p. 10). Let `C` be an `[n, k, d]`-code and
`U_c = ⊗ᵢ H^{cᵢ}`. If distinct codewords `c, c' ∈ C` differ in `t` positions, then for all
`x, x' ∈ {0,1}^n`, `|⟨x|U_c^† U_{c'}|x'⟩| ≤ 2^{−t/2} ≤ 2^{−d/2}`. For the same codeword `c`, distinct
computational-basis labels give orthogonal states. Hence the family satisfies the overlap condition of
Lemma 5.3 with `ε = 2^{−d/2}`: `|⟨x|U_c^† U_{c'}|x'⟩| ≤ 2^{−d/2}` whenever `(c, x) ≠ (c', x')`. -/
theorem eq_2 {n k d : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsLinearCode C k d) :
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x x' : Fin n → ZMod 2,
      ‖braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x')‖ ≤ (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) ∧
      (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) ≤ (2 : ℝ) ^ (-(d : ℝ) / 2)) ∧
    (∀ c ∈ C, ∀ x x' : Fin n → ZMod 2, x ≠ x' →
      braket (hadU c *ᵥ ket x) (hadU c *ᵥ ket x') = 0) ∧
    (∀ c ∈ C, ∀ c' ∈ C, ∀ x x' : Fin n → ZMod 2, (c, x) ≠ (c', x') →
      ‖braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x')‖ ≤ (2 : ℝ) ^ (-(d : ℝ) / 2)) := by sorry

end QTimeLock
