-- Prove2me | Theorems.hex_2a.hex_30.Thm_DaviesMFHeis_lemma_F_3
-- name    : DaviesMFHeis.lemma_F_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:37.928163+00:00
-- url     : https://prove2.me/theorems/2a30a4a5-ad9e-5b5a-83a3-2a77bdf1a576
-- title:
--   Lemma F.3 — the $T_{s,\ell,q}$ are spherical tensor operators (corrected: index $q$ in (3.37); $H=-S^2_{\rm tot}/n$)
-- statement:
--   **Lemma F.3.** Let $T_{s,\ell,q}$ be the operators of Definition F.2, for admissible labels ($s\in\mathcal S$, $2s\ge\ell$, $-\ell\le q\le\ell$). They are spherical tensor operators in the sense of Definition 3.15: each $T_{s,\ell,q}$ lies in $\mathrm{comm}(S_n)$ and
--
--   $$[S^Z_{\rm tot},T_{s,\ell,q}]=q\,T_{s,\ell,q},\qquad S^2_{\rm tot}T_{s,\ell,q}=T_{s,\ell,q}S^2_{\rm tot}=s(s+1)\,T_{s,\ell,q},\qquad -2\mathcal L_{su(2)}(T_{s,\ell,q})=\ell(\ell+1)\,T_{s,\ell,q},$$
--
--   and operators with different admissible labels are orthogonal in the KMS inner product of every Gibbs state $\rho$ of $H$.
--
--   **Formalization Note** $T_{s,\ell,q}=a_s\sum_{m_1,m_2}(-1)^{s-m_1}C^{\ell,q}_{s,m_1,s,-m_2}\sum_r|s,m_1,r\rangle\langle s,m_2,r|$ is built without choosing a basis (see the definitions module).
--
--   Differences from the source:
--   - correction: −2L_{su(2)}(T_{s,ℓ,q}) = ℓ(ℓ+1) T_{s,ℓ,m} (Eq. (3.37)) → −2L_{su(2)}(T_{s,ℓ,q}) = ℓ(ℓ+1) T_{s,ℓ,q}; reason: typo: m is not a label of the operator; (F.9) has T_{s,ℓ,q}
--   - reading: 'spherical tensor operators in the sense of Definition 3.15' → the three eigen-relations, membership in comm(S_n), and KMS orthogonality of distinct labels; reason: Definition 3.15 asks for a KMS-orthogonal family of joint eigenvectors in comm(S_n)
--   - encoding: T_{s,ℓ,q} by its matrix elements in a standard basis |s,m,r⟩ (Definition F.2) → T_{s,ℓ,q} built from E^{(s)}_{m₁m₂} = (S⁻_tot)^{s−m₁} P_{s,s} (S⁺_tot)^{s−m₂}/(ν_{s−m₁}ν_{s−m₂}) = Σ_r |s,m₁,r⟩⟨s,m₂,r|, Condon–Shortley Clebsch–Gordan coefficients by Racah's formula; reason: this is the same operator for every standard basis satisfying (A.5), so no basis has to be chosen
--   - encoding: phase (−1)^{m₁} in (F.4) → phase (−1)^{s−m₁}; reason: the printed power is undefined for half-integer m₁ (odd n); the two differ by the factor (−1)^s, constant on each spin block, which changes neither the eigen-relations, the spans nor the orthonormality
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.3, p. 53

import Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma F.3** (p. 53). For every admissible label `(s, ℓ, q)` the operator `T_{s,ℓ,q}` of
Definition F.2 is a spherical tensor operator in the sense of Definition 3.15: it lies in
`comm(S_n)`, `[S^Z_tot, T] = qT`, `S²_tot T = T S²_tot = s(s+1) T`, `−2L_{su(2)}(T) = ℓ(ℓ+1) T`, and
distinct admissible labels give KMS-orthogonal operators. -/
theorem lemma_F_3 (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (ℓ : ℕ) (q : ℤ) (h : ValidLabel n s ℓ q) :
    Tsph n s ℓ q ∈ commSn n ∧
    Stot n 2 * Tsph n s ℓ q - Tsph n s ℓ q * Stot n 2 = (q : ℂ) • Tsph n s ℓ q ∧
    S2tot n * Tsph n s ℓ q = ((s * (s + 1) : ℝ) : ℂ) • Tsph n s ℓ q ∧
    Tsph n s ℓ q * S2tot n = ((s * (s + 1) : ℝ) : ℂ) • Tsph n s ℓ q ∧
    (-2 : ℂ) • Lsu2 n (Tsph n s ℓ q) = ((ℓ * (ℓ + 1) : ℕ) : ℂ) • Tsph n s ℓ q ∧
    ∀ β : ℝ, ∀ s' : ℝ, ∀ ℓ' : ℕ, ∀ q' : ℤ, ValidLabel n s' ℓ' q' → (s, ℓ, q) ≠ (s', ℓ', q') →
      kmsInner β (Tsph n s ℓ q) (Tsph n s' ℓ' q') = 0 := by sorry

end DaviesMFHeis
