-- Prove2me | Theorems.hex_42.hex_3d.Thm_QCatCVQC_claim_1
-- name    : QCatCVQC.claim_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:47.617253+00:00
-- url     : https://prove2.me/theorems/423d02e1-ba9e-5104-bd01-4cc163f1cb6c
-- title:
--   Claim 1 — state recovery of Construction 1
-- statement:
--   Consider Construction 1 with internal parameter $\kappa$, $n=\kappa^2$, a prime $2^{8\kappa}\le q<2^{8\kappa+1}$, $m=\lceil c_0n\log_2q\rceil$, $\sigma=n$, $\sigma'=2^{3\kappa}mB$, $B=\lceil t\sigma\rceil$, $B'=\lceil t\sigma'\rceil$, $t=\kappa+\lceil\log_2(16m)\rceil+10$. Let $p$ be the mass function of $\chi^m_{B'}$, $c_e=\sum_{z\in\mathbb Z^m}\sqrt{p(z)p(z-e)}$ and $\eta_e=1-c_e$. For all sufficiently large $\kappa$:
--
--   1. $\eta_e\le2^{-4\kappa}$ for every setup error $e\in[-B,B]^m$;
--   2. on a good recovery key ($u=As+e\bmod q$ and a decoder that returns $(x,z)$ on $Ax+z$ for all $x$ and all integer $z$ with $\|z\|_2\le R=q/(C\sqrt{n\log_2q})$) and with ideal preparation, the recovered channel after discarding $y$ is $\Lambda_e(\rho)=c_e\rho+(1-c_e)\mathcal D_Z(\rho)$, with the identity on any reference;
--   3. $\tfrac12\|\Lambda_e-\mathrm{Id}\|_\diamond=\eta_e/2$;
--   4. for every pure input on $\mathcal A,\mathcal B$, with $D_y$ the trace distance of the recovered state conditioned on $y$ from the input, $\mathbb E_y[D_y^2]\le\eta_e/2$ and $\Pr[D_y>\tau]\le\eta_e/(2\tau^2)$.
--
--   These estimates give the $(1-2^{-\lambda})$-state recovery of Theorem 7.
--
--   Differences from the source:
--   - reading: 'The above construction has (1 − 2^{−λ})-state recovery' (headline sentence) → the 'more precisely' estimates (1)-(4), from which the headline follows with the choice of κ at the end of the proof; the headline itself is Theorem 7; reason: the headline needs the full family of Construction 1 including the [MP11] trapdoor generator, which is quoted (Theorem 8) and not formalized
--   - encoding: Invert_MP on a key satisfying Good_MP → any decoder inv with inv(Ax + z mod q) = (x, z) for all x ∈ ℤ_q^n and all integer z with ‖z‖₂ ≤ R; reason: Recover uses only this correctness; Good_MP is exactly this property
--   - reading: for sufficiently large κ (c₀, C sufficiently large universal constants) → for all C, c₀ > 0 there is κ₀ with the claims for all κ ≥ κ₀; reason: explicit quantification of the threshold
--   - encoding: XOR of the binary encoding of the decoder's output, fixed failure encoding → residues in ⌈log₂ q⌉ bits, z_i + B' in ⌈log₂(2B'+1)⌉ bits, failure = all zeros; reason: any fixed injective encoding; only the honest branches matter
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 26-28 (PDF 29-31), Claim 1

import Mathlib
import Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 1** (Section 4.1, proof of Theorem 7; arXiv:2602.09282v2, pp. 26–28, PDF 29–31).
For Construction 1 with internal parameter `κ` (for all sufficiently large `κ`, depending on the
constants `C` of the decoder and `c₀` of `m = ⌈c₀ n log₂ q⌉`), `n = κ²`, a prime
`2^{8κ} ≤ q < 2^{8κ+1}`, `σ = n`, `σ' = 2^{3κ} m B`, `B = ⌈tσ⌉`, `B' = ⌈tσ'⌉`,
`t = κ + ⌈log₂(16m)⌉ + 10`; let `p` be the normalized mass function of `χ^m_{B'}`,
`c_e = Σ_z √(p(z)p(z − e))`, `η_e = 1 − c_e`. Then:
1. `η_e ≤ 2^{-4κ}` for every setup error `e ∈ [−B, B]^m`;
2. for a good recovery key (`u = As + e mod q`, `e ∈ [−B, B]^m`, and a decoder `Invert` that returns
   `(x, z)` on `Ax + z` for every `x ∈ ℤ_q^n` and every integer `z` with `‖z‖₂ ≤ R = q/(C√(n log₂ q))`)
   and ideal preparation, after discarding `y` the recovered channel is
   `Λ_e(ρ) = c_e ρ + (1 − c_e) D_Z(ρ)` (with the identity on any reference);
3. `½‖Λ_e − Id‖_⋄ = η_e/2`;
4. for every pure input on `A, B` with recovered conditional states at trace distance `D_y` from the
   input: `E_y[D_y²] ≤ η_e/2` and `Pr[D_y > τ] ≤ η_e/(2τ²)`. -/
theorem claim_1 (C c₀ : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ q : ℕ, q.Prime → 2 ^ (8 * κ) ≤ q → q < 2 ^ (8 * κ + 1) →
      let n := κ ^ 2
      let m := ⌈c₀ * (n : ℝ) * Real.logb 2 q⌉₊
      (∀ e : Fin m → ℤ, (∀ i, |e i| ≤ (c1B κ m : ℤ)) → c1η κ m e ≤ 1 / 2 ^ (4 * κ)) ∧
      ∀ (A : Fin m → Fin n → ℤ) (s : Fin n → ℤ) (e : Fin m → ℤ),
        (∀ i j, 0 ≤ A i j ∧ A i j < q) → (∀ i, |e i| ≤ (c1B κ m : ℤ)) →
        let u : Fin m → ℤ := fun i => ((∑ j, A i j * s j) + e i) % (q : ℤ)
        ∀ inv : (Fin m → ℤ) → Option ((Fin n → ℤ) × (Fin m → ℤ)),
          (∀ x : Fin n → ℤ, (∀ j, 0 ≤ x j ∧ x j < q) → ∀ z : Fin m → ℤ,
            ((∑ i, (z i : ℝ) ^ 2) ≤ ((q : ℝ) / (C * Real.sqrt (n * Real.logb 2 q))) ^ 2) →
            inv (fun i => ((∑ j, A i j * x j) + z i) % (q : ℤ)) = some (x, z)) →
          (∀ (Rf : Type) [Fintype Rf] [DecidableEq Rf] (ψ : Rf × Bool → ℂ),
            ∑ y ∈ c1Y m q, c1RecState κ n m q A u inv ψ y =
              (c1c κ m e : ℂ) • proj ψ + ((1 - c1c κ m e : ℝ) : ℂ) • dephase2 (proj ψ)) ∧
          halfDiamond (c1Λ κ m e) idOp = c1η κ m e / 2 ∧
          ∀ (Rf : Type) [Fintype Rf] [DecidableEq Rf] (ψ : Rf × Bool → ℂ), IsUnitVec ψ →
            let Py := fun y => (c1RecState κ n m q A u inv ψ y).trace.re
            let Dy := fun y => traceDist ((Py y)⁻¹ • c1RecState κ n m q A u inv ψ y) (proj ψ)
            (∑ y ∈ c1Y m q, Py y * Dy y ^ 2 ≤ c1η κ m e / 2) ∧
            ∀ τ : ℝ, 0 < τ → (∑ y ∈ c1Y m q, if τ < Dy y then Py y else 0) ≤ c1η κ m e / (2 * τ ^ 2) := by sorry

end QCatCVQC
