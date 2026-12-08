-- Prove2me | Theorems.hex_25.hex_61.Thm_SwapSchur_lemma_1
-- name    : SwapSchur.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:49.824023+00:00
-- url     : https://prove2.me/theorems/2561b913-a732-5989-bcd7-dd6de5d4ddf8
-- title:
--   Lemma 1: antisymmetrizing the first column leaves |Λ⟩⟨Λ| ⊗ the twirled representative state of λ ∖ λ′_1; reduced states on more than λ′_1 qudits have no antisymmetric support
-- statement:
--   Let $\lambda\vdash n$ (at most $d$ rows), $S_1=\{0,\dots,\lambda'_1-1\}$, $|\Lambda_{S_1}\rangle=|0\wedge\cdots\wedge(\lambda'_1-1)\rangle$ on $S_1$ and $|\phi_{\lambda\setminus\lambda'_1}\rangle$ the representative state of $\lambda$ without its first column on the remaining qudits. Then
--
--   1. $\Pi^-_{S_1}\mathcal T(|\phi_\lambda\rangle\langle\phi_\lambda|)\Pi^-_{S_1}=c\,|\Lambda_{S_1}\rangle\langle\Lambda_{S_1}|\otimes\mathcal T(|\phi_{\lambda\setminus\lambda'_1}\rangle\langle\phi_{\lambda\setminus\lambda'_1}|)$ with $c>0$ (Eq. (29));
--   2. for every SU($d$)-invariant $M$ and every set $S$ of qudits with $d\ge|S|>\lambda'_1$, $\mathrm{Tr}_{\bar S}(M|\phi_\lambda\rangle\langle\phi_\lambda|M^\dagger)$ and $\mathrm{Tr}_{\bar S}(M\mathcal T(|\phi_\lambda\rangle\langle\phi_\lambda|)M^\dagger)$ have no support on the fully antisymmetric subspace of the $|S|$ qudits (Eq. (30)).
--
--   Differences from the source:
--   - reading: "∝" in (29) → = c · (…) with c > 0; reason: the left side is nonzero (identity term of the twirl), so the multiple is positive
--   - encoding: |Λ_{S1}⟩⟨Λ_{S1}| ⊗ T(|ϕ_{λ∖λ′1}⟩⟨ϕ_{λ∖λ′1}|) on S_1 and its complement → the tensor product across S_1 and S_1ᶜ, ϕ_{λ∖λ′1} placed on the qudits of S_1ᶜ in increasing order, the twirl over permutations of S_1ᶜ; reason: Lean convention; the twirled state does not depend on the placement
--   - encoding: "no support on the fully antisymmetric subspace" → Π⁻ τ Π⁻ = 0 for the reduced operator τ, Π⁻ the antisymmetric projector of the |S| qudits of S; reason: for positive semidefinite τ this is the same
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 1, p. 6 (restated p. 25)

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 1**, arXiv:2610.02103v1, p. 6 (restated p. 25). Let `λ ⊢ n` (at most `d` rows),
`S_1 = {0, …, λ'_1 − 1}` the first `λ'_1` qudits, `|Λ_{S_1}⟩ = |0 ∧ ⋯ ∧ (λ'_1 − 1)⟩` on `S_1`, and
`|ϕ_{λ∖λ'_1}⟩` the representative state of `λ` minus its first column on the remaining qudits
(in increasing order). Then
(i) `Π⁻_{S_1} T(|ϕ_λ⟩⟨ϕ_λ|) Π⁻_{S_1} = c |Λ_{S_1}⟩⟨Λ_{S_1}| ⊗ T(|ϕ_{λ∖λ'_1}⟩⟨ϕ_{λ∖λ'_1}|)` with
`c > 0` (Eq. (29));
(ii) for every SU(d)-invariant `X` and every set `S` of qudits with `d ≥ |S| > λ'_1`, the reduced
states `Tr_{S̄}(X |ϕ_λ⟩⟨ϕ_λ| X†)` and `Tr_{S̄}(X T(|ϕ_λ⟩⟨ϕ_λ|) X†)` have no support on the fully
antisymmetric subspace of the `|S|` qudits (Eq. (30)). -/
theorem lemma_1 {n d : ℕ} (lam : Partition d n) :
    let φ : Vec n d := repState n d lam.val
    let S1 : Finset (Fin n) := firstK n (lam.val.colLen 0)
    let wedgeS1 : ({i // i ∈ S1} → Fin d) → ℂ := fun a => wedgeVec S1.card d ((cfgEquiv d S1).symm a)
    let φrest : ({i // i ∈ S1ᶜ} → Fin d) → ℂ :=
      fun a => repState S1ᶜ.card d (dropFirstCol lam.val) ((cfgEquiv d S1ᶜ).symm a)
    (∃ c : ℝ, 0 < c ∧
      antisymOn d S1 * twirl (proj φ) * antisymOn d S1 =
        (c : ℂ) • kronSplit S1 (proj wedgeS1) (twirl (proj φrest))) ∧
    (∀ X : Op n d, IsSUInvariant X → ∀ S : Finset (Fin n), lam.val.colLen 0 < S.card →
      S.card ≤ d →
      antisymOn d (Finset.univ : Finset {i // i ∈ S}) * ptraceKeep S (X * proj φ * Xᴴ) *
          antisymOn d (Finset.univ : Finset {i // i ∈ S}) = 0 ∧
      antisymOn d (Finset.univ : Finset {i // i ∈ S}) * ptraceKeep S (X * twirl (proj φ) * Xᴴ) *
          antisymOn d (Finset.univ : Finset {i // i ∈ S}) = 0) := by sorry

end SwapSchur
