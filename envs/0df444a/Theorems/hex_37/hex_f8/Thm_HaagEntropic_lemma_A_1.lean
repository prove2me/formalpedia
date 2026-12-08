-- Prove2me | Theorems.hex_37.hex_f8.Thm_HaagEntropic_lemma_A_1
-- name    : HaagEntropic.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:28.36258+00:00
-- url     : https://prove2.me/theorems/37f8ffbf-d652-5116-83a4-b4446b70c609
-- title:
--   Lemma A.1 — approximate Petz recovery without faithfulness, constant $\tfrac14$
-- statement:
--   Let $N\subseteq M$ be σ-finite von Neumann algebras, $\phi$ a normal state on $M$ and $\alpha:M\to N$ the modified Petz dual map of Eq. (A.3). Let $\psi$ be a normal state on a σ-finite von Neumann algebra $P$ and $\chi$ a normal state on $P\bar\otimes M$. If $\operatorname{supp}(\chi)\le\operatorname{supp}(\psi\otimes\phi)$ and $D(\chi\|\psi\otimes\phi)<\infty$, then
--   $$D(\chi\,\|\,\psi\otimes\phi)-D(\chi|_{P\bar\otimes N}\,\|\,\psi\otimes\phi|_N)\ \ge\ \tfrac14\,\big\|\chi-\chi|_{P\bar\otimes N}\circ(\mathrm{id}_P\otimes\alpha)\big\|^2,$$
--   the norm being that of functionals on $P\bar\otimes M$.
--
--   Differences from the source:
--   - encoding: abstract σ-finite von Neumann algebras P, N ⊂ M and P ⊗̄ M → concrete von Neumann algebras P ⊆ B(K), N ≤ M ⊆ B(H) and the spatial tensor product on a Hilbert tensor product L = K ⊗ H; reason: every von Neumann algebra is (isomorphic to) a concrete one and ⊗̄ is the spatial tensor product; same instances
--   - encoding: ψ ⊗ ϕ and χ|_{P⊗̄N} ∘ (id_P ⊗ α) → functionals σ, η given as hypotheses by their defining properties (normal, values on elementary tensors); reason: normality determines both uniquely on P ⊗̄ M and both exist
--   - encoding: N σ-finite → not stated; reason: a von Neumann subalgebra of the σ-finite M is σ-finite (restrict a faithful normal state); no instance changes
--   - encoding: the modified Petz dual map α of (A.3) ([80, Eq. (19)]) → the predicate IsPetzAppendixMap: α(x) = α₀(pxp) with α₀ the β₀-average of rotated Petz duals in a standard form; reason: transcription of the cited definition; the Petz dual is independent of the standard form
--   - encoding: (1/4)‖·‖² in ℝ and the inequality in ℝ → the functional norm in ℝ≥0∞, squared and cast to EReal, and the inequality in EReal; reason: the norm of a difference of normal functionals is finite; under D(χ‖ψ⊗ϕ) < ∞ both relative entropies are finite
--   - encoding: Araki relative entropy D(·‖·) of normal positive functionals [74, 75] → HollandsSanders.CFTBound.relEntropy (Kosaki's variational formula, natural log, EReal values in (−∞, +∞]) on the algebra as a set of operators; reason: Kosaki's formula equals Araki's relative entropy for every pair of positive normal functionals, faithful or not, normalized or not; same values
-- source:
--   arXiv:2609.13550v2, Lemma A.1, Eq. (A.4), p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_a2.hex_ea.Def_HaagEntropic_Operators
import Definitions.hex_b2.hex_f3.Def_HaagEntropic_Petz
import Definitions.hex_d1.hex_70.Def_HaagEntropic_Tensor

/-!
Lemma A.1 of Liu and van Luijk, arXiv:2609.13550v2, p. 14: approximate Petz recovery without
faithfulness.
-/

namespace HaagEntropic

open HollandsSanders.CFTBound

/-- Lemma A.1 (p. 14, Eq. (A.4)). Let `N ⊆ M ⊆ B(H)` be σ-finite von Neumann algebras (σ-finiteness of `M` gives that of `N`), `ϕ` a normal
state on `M` and `α : M → N` the map of Eq. (A.3); let `ψ` be a normal state on a σ-finite von
Neumann algebra `P ⊆ B(K)` and `χ` a normal state on `P ⊗̄ M` (on `L = K ⊗ H`). If
`supp χ ≤ supp(ψ ⊗ ϕ)` and `D(χ ‖ ψ ⊗ ϕ) < ∞`, then
`D(χ ‖ ψ ⊗ ϕ) − D(χ|_{P ⊗̄ N} ‖ ψ ⊗ ϕ|_N) ≥ ¼ ‖χ − χ|_{P ⊗̄ N} ∘ (id_P ⊗ α)‖²`.
Here `σ = ψ ⊗ ϕ` and `η = χ ∘ (id_P ⊗ α)` are given by their defining properties. -/
theorem lemma_A_1 {K H L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (τ : K →L[ℂ] H →L[ℂ] L) (hτ : IsHilbertTensor τ)
    (P : VonNeumannAlgebra K) (N M : VonNeumannAlgebra H) (hNM : N ≤ M)
    (hP : IsSigmaFinite (P : Set (K →L[ℂ] K))) (hM : IsSigmaFinite (M : Set (H →L[ℂ] H)))
    (ϕ : (H →L[ℂ] H) → ℂ) (hϕ : IsNormalState (M : Set (H →L[ℂ] H)) ϕ)
    (α : (H →L[ℂ] H) → (H →L[ℂ] H))
    (hα : IsPetzAppendixMap (N : Set (H →L[ℂ] H)) (M : Set (H →L[ℂ] H)) ϕ α)
    (ψ : (K →L[ℂ] K) → ℂ) (hψ : IsNormalState (P : Set (K →L[ℂ] K)) ψ)
    (χ : (L →L[ℂ] L) → ℂ)
    (hχ : IsNormalState (vnTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L)) χ)
    (σ : (L →L[ℂ] L) → ℂ)
    (hσ : IsProductFunctional τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) ψ ϕ σ)
    (η : (L →L[ℂ] L) → ℂ)
    (hη : IsComposedWithIdTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) χ α η)
    (hsupp : supp (vnTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L)) χ ≤
      supp (vnTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L)) σ)
    (hfin : relEntropy (vnTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L))
      χ σ < ⊤) :
    ((1 / 4 : ℝ) : EReal) *
        ((funcNorm (vnTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L))
          (χ - η) ^ 2 : ENNReal) : EReal) ≤
      relEntropy (vnTensor τ (P : Set (K →L[ℂ] K)) (M : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L)) χ σ
        - relEntropy (vnTensor τ (P : Set (K →L[ℂ] K)) (N : Set (H →L[ℂ] H)) : Set (L →L[ℂ] L))
          χ σ := by sorry

end HaagEntropic
