-- Prove2me | Theorems.hex_17.hex_2e.Thm_GaussConstCopies_theorem_1_1
-- name    : GaussConstCopies.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:26.818832+00:00
-- url     : https://prove2.me/theorems/172edccb-6d13-530f-a035-a0d443390dfe
-- title:
--   Theorem 1.1 — fermionic and bosonic Gaussianity are testable with $2\lceil8\varepsilon^{-2}\ln\frac1\delta\rceil$ resp. $4\lceil48\varepsilon^{-2}\ln\frac1\delta\rceil$ copies, independent of $m$
-- statement:
--   **Testing Gaussianity with constant sample complexity.** Both fermionic and bosonic systems admit tests that use $O(\varepsilon^{-2}\log\delta^{-1})$ copies of a state $|\psi\rangle$, independently of the number of modes $m$. For all $\varepsilon\in(0,1]$, $\delta\in(0,1)$ and every $m$ there is an $N$-copy test $E$ ($0\le E\le I$ on $H_m^{\otimes N}$) with:
--
--   - **completeness:** if $\psi$ is Gaussian, $E$ accepts $\psi^{\otimes N}$ with probability $1$;
--   - **soundness:** if $|\langle\phi|\psi\rangle|^2\le1-\varepsilon^2$ for all Gaussian $\phi$, then $E$ accepts with probability at most $\delta$, i.e. rejects with probability at least $1-\delta$.
--
--   The copy counts are:
--
--   - **fermions** ($G_m$ the pure fermionic Gaussian states): $N\le2\lceil8\varepsilon^{-2}\ln(1/\delta)\rceil$;
--   - **bosons** ($G_m$ the pure bosonic Gaussian states with arbitrary mean, on $L^2(\mathbb R^m)\cong\ell^2(\mathbb N^m)$): $N\le4\lceil48\varepsilon^{-2}\ln(1/\delta)\rceil$.
--
--   Both bounds depend only on $\varepsilon$ and $\delta$.
--
--   Differences from the source:
--   - reading: O(ε⁻² log(1/δ)) copies → N ≤ 2⌈8 ε⁻² ln(1/δ)⌉ (fermions) and N ≤ 4⌈48 ε⁻² ln(1/δ)⌉ (bosons), uniformly in m; reason: the explicit counts supplied by the proofs (Corollary 5.3, p. 12; Corollary 6.8 with Theorem 6.7's constant 48, p. 17); they imply the O(·) claim, while the literal uniform form N ≤ C ε⁻² log(1/δ) fails as δ → 1
--   - reading: ε, δ left implicit in Theorem 1.1 → ε ∈ (0, 1], δ ∈ (0, 1); reason: ε is the trace-distance threshold (p. 1), so ε ≤ 1, with ε = 1 included; δ ∈ (0, 1) is the range of Corollaries 5.3 and 6.8, of which Theorem 1.1 is the summary
--   - encoding: a test using N copies; 'always accepts'; 'rejects with probability at least 1 − δ' → an operator E on ℓ²(ι^N) with 0 ≤ E ≤ I; ⟨ψ^{⊗N}, E ψ^{⊗N}⟩ = 1; ⟨ψ^{⊗N}, E ψ^{⊗N}⟩ ≤ δ; reason: the acceptance operator of a two-outcome measurement and its acceptance probability
--   - encoding: fermionic Fock space F_∧(ℂ^m) with Majoranas c_1, …, c_{2m} → Jordan–Wigner model ℓ²({0,1}^m) with the published FermiCap.Gaussian.majorana m p, p = 0, …, 2m−1 (c_{2k−1}, c_{2k} ↦ p = 2k−2, 2k−1); reason: the identification of p. 10; 0-based indices only relabel
--   - encoding: G_m = G⁺_m ∪ G⁻_m, the Gaussian-unitary orbits of standard basis states (p. 10) → Gf m: unit vectors U|x⟩, U unitary with U c_j U† = Σ_k R_kj c_k for some R ∈ SO(2m), x ∈ {0,1}^m; reason: the paper's description of G_m; global phases are included because such U are determined only up to a phase
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: G_m = {ψ ∝ D_r U_S|0⟩} (equivalently ψ(x) = exp(polynomial of degree 2)) → Gb m: unit ψ with (Σ_k (S_jk + i S_{m+j,k}) R_k + γ_j) ψ = 0 for all j, some S ∈ Sp(2m) and γ ∈ ℂ^m; reason: D_r U_S|0⟩ is the ray annihilated by the transformed annihilators D_r U_S a_j U_S† D_r†; as (S, r) range over Sp(2m) × ℝ^{2m} these are exactly the stated operators
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 1.1, p. 1

import Definitions.hex_32.hex_05.Def_GaussConstCopies_Fermion
import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson

namespace GaussConstCopies

/-- **Theorem 1.1 (Testing Gaussianity with constant sample complexity)** (arXiv:2610.06794v2,
Theorem 1.1, p. 1). Both fermionic and bosonic systems admit tests using `O(ε⁻² log δ⁻¹)` copies,
independently of the number of modes `m`: for `ε ∈ (0, 1]` (a trace-distance threshold), `δ ∈ (0, 1)` and every `m` there is an `N`-copy test
`E` (`0 ≤ E ≤ I` on `H_m^{⊗N}`) that always accepts every Gaussian `ψ` and accepts with probability at
most `δ` (rejects with probability at least `1 − δ`) every pure state with `|⟨ϕ|ψ⟩|² ≤ 1 − ε²` for
all Gaussian `ϕ`, where
* fermions (`G_m` on the Jordan–Wigner Fock space): `N ≤ 2 ⌈8 ε⁻² ln(1/δ)⌉`;
* bosons (`G_m` the pure Gaussian states with arbitrary mean on `ℓ²(ℕ^m) ≅ L²(ℝ^m)`):
  `N ≤ 4 ⌈48 ε⁻² ln(1/δ)⌉`.
The bounds on `N` depend only on `ε, δ`. -/
theorem theorem_1_1 :
    (∀ (m : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, N ≤ 2 * ⌈8 / ε ^ 2 * Real.log (1 / δ)⌉₊ ∧
        ∃ E : Ell2 (Fin N → FermiCap.Gaussian.Qubits m) →L[ℂ]
            Ell2 (Fin N → FermiCap.Gaussian.Qubits m),
          IsTest E ∧ (∀ ψ ∈ Gf m, acc E (tpow N ψ) = 1) ∧
            ∀ ψ : FockF m, ‖ψ‖ = 1 → (∀ ϕ ∈ Gf m, ‖inner ℂ ϕ ψ‖ ^ 2 ≤ 1 - ε ^ 2) →
              acc E (tpow N ψ) ≤ δ) ∧
    (∀ (m : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, N ≤ 4 * ⌈48 / ε ^ 2 * Real.log (1 / δ)⌉₊ ∧
        ∃ E : Ell2 (Fin N → FockIdx m) →L[ℂ] Ell2 (Fin N → FockIdx m),
          IsTest E ∧ (∀ ψ ∈ Gb m, acc E (tpow N ψ) = 1) ∧
            ∀ ψ : FockB m, ‖ψ‖ = 1 → (∀ ϕ ∈ Gb m, ‖inner ℂ ϕ ψ‖ ^ 2 ≤ 1 - ε ^ 2) →
              acc E (tpow N ψ) ≤ δ) := by sorry

end GaussConstCopies
