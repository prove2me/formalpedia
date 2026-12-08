-- Prove2me | Theorems.hex_3c.hex_28.Thm_SwapSchur_lemma_2
-- name    : SwapSchur.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.928681+00:00
-- url     : https://prove2.me/theorems/3c287973-9bbc-5d52-a6d6-a286a13040cb
-- title:
--   Lemma 2: for SU(d)-invariant measurements on the λ-isotypic component, more than λ′_1 qudits carry no antisymmetric support; after antisymmetrizing λ′_1 qudits the rest is in the λ ∖ λ′_1 component
-- statement:
--   Let $\sigma_\lambda$ be a state of $n$ qudits supported on the $\lambda$-isotypic component.
--
--   1. For every SU($d$)-invariant measurement operator $M$ ($M^\dagger M\le I$, $[M,U^{\otimes n}]=0$ for all $U\in SU(d)$) and every set $S_1$ of qudits with $d\ge|S_1|>\lambda'_1$, $\tau_{S_1}=\mathrm{Tr}_{\bar S_1}(M\sigma_\lambda M^\dagger)$ has no support on the totally antisymmetric subspace of the $|S_1|$ qudits.
--   2. If $|S_1|=\lambda'_1$ and $M=\Pi^-_{S_1}\otimes I_{\bar S_1}$, the reduced state $\mathrm{tr}_{S_1}(M\sigma_\lambda)$ of the complementary subsystem is supported on the isotypic component labelled $\lambda\setminus\lambda'_1$ of the $n-\lambda'_1$ remaining qudits.
--
--   Differences from the source:
--   - reading: "be the non-zero (unnormalized) post-measurement reduced state" (31) → no non-zero hypothesis; reason: a description: the zero operator has no antisymmetric support either, so the claim is the same
--   - encoding: the isotypic component labelled λ ∖ λ′_1 of the remaining qudits → isoProjOn S_1ᶜ µ for every partition µ of |S_1ᶜ| whose diagram is λ with its first column removed (dropFirstCol); reason: Lean convention; that diagram has n − λ′_1 = |S_1ᶜ| cells and at most d rows, so µ exists and is unique
--   - encoding: "no support on" / "supported entirely on" → Π⁻ τ Π⁻ = 0 / Π_µ τ Π_µ = τ for the reduced operator τ; reason: for positive semidefinite τ these are the same
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 2, p. 6-7 (restated p. 25)

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 2**, arXiv:2610.02103v1, pp. 6-7 (restated p. 25). Let `σ_λ` be a state of `n` qudits
supported on the `λ`-isotypic component.
(i) For every SU(d)-invariant measurement operator `M` (`M†M ≤ I`, `[M, U^{⊗n}] = 0` for all
`U ∈ SU(d)`) and every set `S_1` of qudits with `d ≥ |S_1| > λ'_1`, the reduced post-measurement
state `τ_{S_1} = Tr_{S̄_1}(M σ_λ M†)` has no support on the totally antisymmetric subspace of the
`|S_1|` qudits.
(ii) If `|S_1| = λ'_1` and `M = Π⁻_{S_1} ⊗ I_{S̄_1}`, then the reduced state `tr_{S_1}(M σ_λ)` of the
complementary subsystem is supported on the isotypic component labelled `λ ∖ λ'_1` (the
partition of `n − λ'_1` obtained by removing the first column of `λ`). -/
theorem lemma_2 {n d : ℕ} (lam : Partition d n) (σ : Op n d) (hσ : IsDensity σ)
    (hlam : isotypicProjector lam * σ * isotypicProjector lam = σ) :
    (∀ M : Op n d, (1 - Mᴴ * M).PosSemidef → IsSUInvariant M →
      ∀ S1 : Finset (Fin n), lam.val.colLen 0 < S1.card → S1.card ≤ d →
        antisymOn d (Finset.univ : Finset {i // i ∈ S1}) * ptraceKeep S1 (M * σ * Mᴴ) *
          antisymOn d (Finset.univ : Finset {i // i ∈ S1}) = 0) ∧
    (∀ S1 : Finset (Fin n), S1.card = lam.val.colLen 0 →
      ∀ mu : Partition d S1ᶜ.card, mu.val = dropFirstCol lam.val →
        isoProjOn S1ᶜ mu * ptraceKeep S1ᶜ (antisymOn d S1 * σ) * isoProjOn S1ᶜ mu =
          ptraceKeep S1ᶜ (antisymOn d S1 * σ)) := by sorry

end SwapSchur
