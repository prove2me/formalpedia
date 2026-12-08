-- Prove2me | Theorems.hex_1f.hex_b8.Thm_DIQKDCollective_theorem_main
-- name    : DIQKDCollective.theorem_main
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:51.160575+00:00
-- url     : https://prove2.me/theorems/1fb8eb4b-3f71-5bfe-aa95-b1a8c57b7549
-- title:
--   Theorem (Eq. (3)) — after symmetrization, $\chi(B_1:E)\le h\big((1+\sqrt{(S/2)^2-1})/2\big)$ for every device-independent attack
-- statement:
--   Let $\rho_{ABE}$ be a density operator on $\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^e$, where the finite dimensions are fixed by Eve. Let $A_1,A_2$ (Alice) and $B_1,B_2$ (Bob) be two-outcome measurements (POVMs) with outcomes $\pm1$, and let $S$ be their CHSH value on $\rho_{AB}=\operatorname{Tr}_E\rho_{ABE}$. Then, after Alice and Bob have symmetrized their marginals (a public, random flip of both outcome bits on half of the runs, known to Eve), the Holevo quantity between Bob's $B_1$ outcome and Eve satisfies
--   $$\chi(B_1:E)\le F(S)=h\Big(\frac{1+\sqrt{(S/2)^2-1}}{2}\Big).$$
--   Here $h$ is the binary entropy in bits, and $F(S)=1$ for $|S|\le2$.
--
--   Differences from the source:
--   - generalization: "a set of measurements yielding a violation S of the CHSH inequality" (S > 2) → every value of S, with F(S) = 1 for |S| ≤ 2 (Real.sqrt); reason: for |S| ≤ 2 the bound is h(1/2) = 1 ≥ χ, since B1 is binary; S < −2 reduces to S > 2 by A_i → −A_i, which changes neither χ nor (S/2)². For S > 2 it is the printed statement
--   - generalization: a pure state |ψ_ABE⟩ with H_A = H_B = ℂ^d → any density operator ρ_ABE on ℂ^a ⊗ ℂ^b ⊗ ℂ^e with independent finite dimensions; reason: a pure state with a = b is a special case; a mixed state is purified into a larger E, which can only increase χ
--   - generalization: measurements {A1, A2, B1, B2} with outcomes ±1 → two-outcome POVMs (IsPOVM2), outcome true = +1; reason: projective measurements are a special case; the proof's Step 1 dilates POVMs
--   - reading: "after Alice and Bob have symmetrized their marginals, χ(B1 : E)" with χ(B1 : E) = S(ρ_E) − ½ Σ_b1 S(ρ_E|b1) (Eq. (2)) → chiSym: the Holevo quantity of the symmetrized cq state, Eve holding E and the flip bit; reason: the flip is public and "would be known to Eve" (p. 2); the ½ in (2) is the uniform marginal after symmetrization
--   - encoding: Eve's Hilbert space H_E of unspecified dimension → a finite type e; reason: for a pure |ψ_ABE⟩ the support of ρ_E has dimension at most d_A·d_B, so a finite-dimensional E loses nothing
--   - encoding: entropies S, h → base-2 von Neumann entropy (ShadowTomography.QuantumLB.vnEntropy) and binary entropy (WildeQIT.binaryEntropy); reason: the paper works in bits: I(A0 : B1) = 1 − h(Q)
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Theorem (unnumbered, p. 2)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Theorem** (p. 2, Eq. (3)). For every tripartite state `ρ_ABE` on `ℂ^a ⊗ ℂ^b ⊗ ℂ^e`
(finite dimensions, chosen by Eve; the paper's pure `|ψ_ABE⟩` is a special case) and every
two-outcome measurements `A₁, A₂` (Alice) and `B₁, B₂` (Bob) with outcomes `±1`, the Holevo
quantity between Bob's `B₁` outcome and Eve after the marginals are symmetrized (Eve also
holds the public flip bit) is at most `F(S) = h((1 + √((S/2)² − 1))/2)`, where `S` is the CHSH
value of `ρ_AB = Tr_E ρ_ABE`. No hypothesis on `S` is needed: for `|S| ≤ 2`, `F(S) = 1`. -/
theorem theorem_main {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e]
    (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (hρ : IsDensity ρ)
    (A₁ A₂ : POVM2 a) (B₁ B₂ : POVM2 b)
    (hA₁ : IsPOVM2 A₁) (hA₂ : IsPOVM2 A₂) (hB₁ : IsPOVM2 B₁) (hB₂ : IsPOVM2 B₂) :
    chiSym ρ B₁ ≤ Fbound (chsh (traceOutE ρ) A₁ A₂ B₁ B₂) := by sorry

end DIQKDCollective
