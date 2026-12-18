-- Prove2me | Theorems.hex_07.hex_ca.Thm_NLTMGauged_lemma_11
-- name    : NLTMGauged.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:30.451714+00:00
-- url     : https://prove2.me/theorems/07cab41c-5fa0-5f94-9b96-bd3b9882c0b4
-- title:
--   Lemma 11 — the gauged code dimension is positive and divisible by a prime p_ν ≥ 2ν+1 (abstract gauging data; primitive prime divisors)
-- statement:
--   The full gauged code dimension satisfies $0<K_\nu$, $p_\nu\mid K_\nu$, $p_\nu\ge2\nu+1\to\infty$. Stated in two parts.
--
--   (A) Let $F$ be a finite field of characteristic 2 and let abstract gauging data be given: cochain complexes A, B ($1\to2\to3$) and E ($2\to3\to4$) with coordinate bases and forms $T_1,T_2,T_3$ (the forms $\tilde I_\xi$ on degrees $(1,2,3),(2,1,3),(2,2,2)$) satisfying the Leibniz identities of Eq. (76). Let $\rho$ be an $F$-linear chain automorphism of A and B with $\rho^p=1$ in degree 2 for a prime $p$, preserving the forms on cocycles (Eq. (115)). Let $a_0,b_0$ be 2-cocycles, $\lambda:=\tilde I(a_0,b_0,\cdot)$ on $E^2$, with $\lambda(w_0)\ne0$ for some cocycle $w_0$, and suppose $\tilde I(a,b,w)=0$ for all cocycles $a,w$ whenever $b$ is a 2-cocycle with $[\rho b]=[b]$. Then the gauged code $\mathcal C_G=\ker H_G$ of Eqs. (78), (79), (109) has $0<\dim\mathcal C_G$ and $p\mid\dim\mathcal C_G$.
--
--   (B) For $s_0=2^h$ ($h\ge1$) and $\nu\ge2$, every primitive prime divisor $p$ of $s_0^{2\nu}-1$ ($p\nmid s_0^k-1$ for $1\le k<2\nu$) satisfies $p\ge2\nu+1$ and $p\mid e_\nu=(s_0^{2\nu}-1)/(s_0+1)$ (Eq. (88)); and such a prime exists for every sufficiently large $\nu$ (Eq. (87)).
--
--   Differences from the source:
--   - generalization: K_ν = dim C_G for the paper's family (cover X_ν, sheaves F, G, H, cycle ξ of [LLL26a]/[GJ26], ρ = (diag(ω, ω⁻¹), I, I, I), Ĩ_ξ(a,b,e) = I_ξ(a, b − ρb, πe), λ = Ĩ_ξ(a₀, b₀, ·)) → dim C_G for any abstract gauging data over a finite field of characteristic 2 satisfying the Leibniz identities (76), a chain automorphism ρ of order dividing a prime p preserving the forms on cocycles (115), cocycles a₀, b₀ with λ(w₀) ≠ 0, and vanishing of Ĩ(a, b, w) on cocycles when [ρb] = [b]; reason: the paper fixes its family only by reference; its data satisfy these hypotheses by Eqs. (76), (92), (104), (115) and Lemma 10, so the abstract statement specializes to the paper's K_ν
--   - generalization: p_ν for ν in the paper's sequence of odd ν, 'for every sufficiently large ν' → every ν ≥ 2 and every primitive prime divisor p of s₀^{2ν} − 1, with existence for all ν ≥ ν₀; reason: the argument needs only ord_p(s₀) = 2ν > 2; ν = 1 is excluded because p ∣ e_ν fails there (s₀ = 2, p = 3, e₁ = 1), which the paper's 'sufficiently large' also excludes
--   - encoding: F_q with q = 2^{s_q} → any finite field F with an algebra structure over ZMod 2 (characteristic 2); reason: these are exactly the fields F_{2^s}
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Lemma 11, p. 23

import Mathlib
import Definitions.hex_40.hex_b9.Def_NLTMGauged_Gauging

open Matrix

namespace NLTMGauged

/-- **Lemma 11** (arXiv:2609.40220v1, p. 23), in a declared abstract form: the full gauged code
dimension satisfies `0 < K_ν`, `p_ν ∣ K_ν`, `p_ν ≥ 2ν + 1 → ∞`.

(A) *Orbit counting.* Let `F` be a finite field of characteristic `2` and `D` abstract gauging data
(three cochain complexes and the forms `T1, T2, T3`, see `GaugingData`) satisfying the Leibniz
identities `D.Commutes`. Let `ρ` be an `F`-linear chain automorphism of the blocks `A` and `B`
(degrees `1 → 2 → 3`) with `ρ^p = 1` in degree `2` for a prime `p`, preserving the forms
(`Ĩ(ρx, ρy, z) = Ĩ(x, y, z)` on cocycles, Eq. (115)). Let `a₀, b₀` be `2`-cocycles,
`λ := Ĩ(a₀, b₀, ·)` on `E²`, nonzero on some cocycle `w₀`, and suppose `Ĩ(a, b, w) = 0` for all
cocycles `a, w` whenever `b` is a `2`-cocycle with `[ρb] = [b]` (as `Ĩ(a,b,e) = I_ξ(a, b − ρb, πe)`
gives). Then the gauged code `C_G = ker H_G` of Eqs. (78), (79), (109) has `0 < dim C_G` and
`p ∣ dim C_G`.

(B) *The prime.* For `s₀ = 2^h` (`h ≥ 1`) and `ν ≥ 2`, every primitive prime divisor `p` of
`s₀^{2ν} − 1` (`p ∤ s₀^k − 1` for `1 ≤ k < 2ν`) satisfies `p ≥ 2ν + 1` and
`p ∣ e_ν = (s₀^{2ν} − 1)/(s₀ + 1)` (Eq. (88)); and such a prime exists for every sufficiently
large `ν` (Eq. (87), [Rib04]). -/
theorem lemma_11 :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
      (D : GaugingData F) (p : ℕ)
      (ρA1 : (Fin D.a1 → F) ≃ₗ[F] (Fin D.a1 → F)) (ρA2 : (Fin D.a2 → F) ≃ₗ[F] (Fin D.a2 → F))
      (ρA3 : (Fin D.a3 → F) ≃ₗ[F] (Fin D.a3 → F))
      (ρB1 : (Fin D.b1 → F) ≃ₗ[F] (Fin D.b1 → F)) (ρB2 : (Fin D.b2 → F) ≃ₗ[F] (Fin D.b2 → F))
      (ρB3 : (Fin D.b3 → F) ≃ₗ[F] (Fin D.b3 → F))
      (a₀ : Fin D.a2 → F) (b₀ : Fin D.b2 → F) (w₀ : Fin D.e2 → F),
      D.IsComplex → D.Commutes → p.Prime →
      -- `ρ` is a chain map on the blocks `A` and `B`
      (∀ x, D.dA1 *ᵥ ρA1 x = ρA2 (D.dA1 *ᵥ x)) → (∀ x, D.dA2 *ᵥ ρA2 x = ρA3 (D.dA2 *ᵥ x)) →
      (∀ x, D.dB1 *ᵥ ρB1 x = ρB2 (D.dB1 *ᵥ x)) → (∀ x, D.dB2 *ᵥ ρB2 x = ρB3 (D.dB2 *ᵥ x)) →
      -- `ρ` has order dividing `p` in degree `2`
      (∀ x, (ρA2 ^ p) x = x) → (∀ x, (ρB2 ^ p) x = x) →
      -- invariance of the forms on cocycles (Eq. (115))
      (∀ u b e, D.dA1 *ᵥ u = 0 → D.dB2 *ᵥ b = 0 → D.dE3 *ᵥ e = 0 →
        D.T1 (ρA1 u) (ρB2 b) e = D.T1 u b e) →
      (∀ a v e, D.dA2 *ᵥ a = 0 → D.dB1 *ᵥ v = 0 → D.dE3 *ᵥ e = 0 →
        D.T2 (ρA2 a) (ρB1 v) e = D.T2 a v e) →
      (∀ a b w, D.dA2 *ᵥ a = 0 → D.dB2 *ᵥ b = 0 → D.dE2 *ᵥ w = 0 →
        D.T3 (ρA2 a) (ρB2 b) w = D.T3 a b w) →
      -- the base point and the functional `λ = Ĩ(a₀, b₀, ·)`
      D.dA2 *ᵥ a₀ = 0 → D.dB2 *ᵥ b₀ = 0 → D.dE2 *ᵥ w₀ = 0 → D.T3 a₀ b₀ w₀ ≠ 0 →
      -- `ρ`-fixed classes of `B` pair trivially
      (∀ b, D.dB2 *ᵥ b = 0 → (∃ y, D.dB1 *ᵥ y = ρB2 b - b) →
        ∀ a w, D.dA2 *ᵥ a = 0 → D.dE2 *ᵥ w = 0 → D.T3 a b w = 0) →
      0 < Module.finrank ℂ (D.gaugedCode (D.T3 a₀ b₀)) ∧
        p ∣ Module.finrank ℂ (D.gaugedCode (D.T3 a₀ b₀))) ∧
    (∀ h ν p : ℕ, 1 ≤ h → 2 ≤ ν → p.Prime → p ∣ (2 ^ h) ^ (2 * ν) - 1 →
      (∀ k, 1 ≤ k → k < 2 * ν → ¬ p ∣ (2 ^ h) ^ k - 1) →
      2 * ν + 1 ≤ p ∧ p ∣ ((2 ^ h) ^ (2 * ν) - 1) / (2 ^ h + 1)) ∧
    (∀ h : ℕ, 1 ≤ h → ∃ ν₀ : ℕ, ∀ ν, ν₀ ≤ ν → ∃ p : ℕ, p.Prime ∧ p ∣ (2 ^ h) ^ (2 * ν) - 1 ∧
      ∀ k, 1 ≤ k → k < 2 * ν → ¬ p ∣ (2 ^ h) ^ k - 1) := by sorry

end NLTMGauged
