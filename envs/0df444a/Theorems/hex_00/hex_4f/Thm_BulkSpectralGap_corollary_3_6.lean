-- Prove2me | Theorems.hex_00.hex_4f.Thm_BulkSpectralGap_corollary_3_6
-- name    : BulkSpectralGap.corollary_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:49:04.587709+00:00
-- url     : https://prove2.me/theorems/004f2e09-dfba-58c4-8558-073cf1a89f76
-- title:
--   Corollary 3.6 — computational limits for KMS ground states
-- statement:
--   For one-dimensional translation-invariant nearest-neighbour systems with fixed local dimension, uniformly bounded local terms and algebraic matrix entries (the family $F(m)$ of Theorem 3.1, for a universal machine), the following hold.
--
--   1. Deciding whether the fixed product state $\omega_A=\bigotimes|A\rangle$ of Eq. (S65) is a KMS ground state is coRE-complete: failure is semidecidable, and $M(m)$ halts if and only if $\omega_A$ is not a KMS ground state of $F(m)$.
--   2. No computable choice of testing region suffices: for every computable $L:\mathbb N\to\mathbb N$ there is an input $m$ such that
--   $$-i\,\omega_A\big(a^*\delta_{F(m)}(a)\big)\ge4\big(\omega_A(a^*a)-|\omega_A(a)|^2\big)\qquad\text{for every }a\in\mathcal A_{\Lambda(L(m))},\tag{S117}$$
--   yet $\omega_A$ is not a KMS ground state of $F(m)$.
--   3. No algorithm producing convergent rational upper bounds on $\langle P^A_0\rangle_{\max}=\max\{\omega(P^A_0)\mid\omega\text{ a KMS ground state}\}$ (Eq. (S25) at $\gamma=0$) admits a computable convergence rate, even one that only has to be correct on the systems of the class (local dimension $q$, $\|h^{(1)}\|,\|h^{(2)}\|\le C$).
--
--   Differences from the source:
--   - encoding: local interaction matrices with exactly encoded algebraic entries; algorithms; a fixed universal Turing machine $M$ → codes `Inst` (local dimension and, for every entry, an integer polynomial with an isolating rational box), `Computable`/`Partrec` maps on codes, a universal partial recursive code `u` with `Halts u m` for “$M(m)$ halts”; reason: a standard exact encoding; every valid code denotes Hermitian matrices with algebraic entries and every such pair of matrices has a code
--   - encoding: $\|h\|\le C$ → $-C\le h\le C$ (`OpNormLE`); reason: equivalent for Hermitian $h$
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: the fixed vector $|A\rangle$ of Eq. (S58) → the first basis vector of $\mathbb C^q$; reason: the family is existential, so its basis can be ordered with $|A\rangle$ first
--   - generalization: (i) membership in coRE for the class with fixed local dimension → failure of the KMS condition for $\omega_A$ is semidecidable on all valid instances of every local dimension; reason: a procedure for all instances is one for the class
--   - encoding: $\max C(m)$ → supremum in $\overline{\mathbb R}$ of $\{\omega(P^A_0)\}$ over KMS ground states; reason: the set is nonempty and compact (Remark 1.6), so the supremum is the maximum
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Corollary 3.6, p. 35 (proof pp. 35-36)

import Mathlib
import Definitions.hex_45.hex_79.Def_BulkSpectralGap_Instances

open Filter Topology

namespace BulkSpectralGap

/-- **Corollary 3.6** (arXiv:2606.03836v5, pp. 35–36; computational limits for KMS ground states).
For a universal machine `u` there is a computable family `m ↦ F(m)` of exactly encoded 1D
translation-invariant nearest-neighbour chains with fixed local dimension, uniformly bounded
terms and algebraic entries (the construction of Theorem 3.1, with `|A⟩` the first basis
vector), such that:
* (i) deciding whether the product state `ω_A = ⊗|A⟩` is a KMS ground state is coRE-complete: its
  failure is semidecidable on all valid instances, and `M(m)` halts iff `ω_A` is not a KMS ground
  state of `F(m)`;
* (ii) for every computable `L : ℕ → ℕ` there is an input `m` such that `ω_A` satisfies the
  bulk-gap inequality (S117) with `γ = 4` for every `a ∈ A_{Λ(L(m))}`, yet is not a KMS ground
  state of `F(m)`;
* (iii) no algorithm producing convergent rational upper bounds on
  `⟨P^A_0⟩_max = max {ω(P^A_0) | ω a KMS ground state}` admits a computable convergence rate,
  even if it only has to be correct on the valid instances of the class: local dimension `q` and
  `‖h₁‖, ‖h₂‖ ≤ C`. -/
theorem corollary_3_6 (u : Nat.Partrec.Code) (hu : IsUniversal u) :
    ∃ (q : ℕ) (C : ℝ) (F : ℕ → Inst), Computable F ∧
      (∀ m, (F m).IsValid ∧ (F m).dim = q ∧ OpNormLE (F m).h₁ C ∧ OpNormLE (F m).h₂ C) ∧
      -- (i) coRE-completeness
      ((∃ p : Inst →. ℕ, Partrec p ∧
          ∀ x : Inst, x.IsValid → ((p x).Dom ↔ ¬ x.dyn.IsKMSGroundState x.omegaA)) ∧
        ∀ m, Halts u m ↔ ¬ (F m).dyn.IsKMSGroundState (F m).omegaA) ∧
      -- (ii) no computable testing region
      (∀ L : ℕ → ℕ, Computable L → ∃ m,
        (∀ a : Obs (Fin (F m).dim) ((F m).dyn.X.ball (L m)),
          (F m).dyn.GapIneqAt (F m).omegaA 4 ⟨(F m).dyn.X.ball (L m), a⟩) ∧
        ¬ (F m).dyn.IsKMSGroundState (F m).omegaA) ∧
      -- (iii) no computable convergence rate for upper bounds on `⟨P^A_0⟩_max`
      (¬ ∃ (υ : Inst → ℕ → RatCode) (N : Inst → ℕ → ℕ), Computable₂ υ ∧ Computable₂ N ∧
        ∀ x : Inst, x.IsValid → x.dim = q → OpNormLE x.h₁ C → OpNormLE x.h₂ C →
          (∀ s, x.maxProjA0 ≤ (((υ x s).val : ℝ) : EReal)) ∧
          Tendsto (fun s => (((υ x s).val : ℝ) : EReal)) atTop (𝓝 x.maxProjA0) ∧
          ∀ k, (((υ x (N x k)).val : ℝ) : EReal) ≤ x.maxProjA0 + (((2 : ℝ) ^ k)⁻¹ : ℝ)) := by sorry

end BulkSpectralGap
