-- Prove2me | Theorems.hex_23.hex_6e.Thm_PurifMetrology_lemma_S5
-- name    : PurifMetrology.lemma_S5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:29:13.488541+00:00
-- url     : https://prove2.me/theorems/236eca8c-75bb-5b4f-bbc3-cad470f1e92f
-- title:
--   Lemma S5 — uniform upper bound $J(\psi_{\theta,\varphi})|_{\varphi=0}\preceq L\mathbb 1$ over $\check U$ and $\theta\in\overline\Theta$
-- statement:
--   Assume Appendix A (1)–(9) and fix a basis {H_i} of the traceless Hermitian r×r matrices. There is L > 0 such that for every Ǔ ∈ PU(r) and every θ ∈ Θ̄ the QFIM of the (C1) family built on Ǔ satisfies J(ψ_θ,φ)|_{φ=0} ⪯ L · 1.
--
--   Differences from the source:
--   - encoding: A ⪰ B (Loewner order) → (A − B).PosSemidef; reason: the definition of ⪰ on p. 2
--   - encoding: QFIM J (SLD), Eq. (F2) for ρθ and (C19) for pure states → qfim: Eq. (F2) over Mathlib's eigenbasis of ρ x, sum over λ_k + λ_{k′} > 0, for every density-matrix family; the pure family is ϕ ↦ |ψ_ϕ⟩⟨ψ_ϕ|, where (F2) equals (C19); reason: (F2) is basis independent and is the paper's formula; one definition covers the mixed and the pure families
--   - reading: (9): ρθ "along with all regularity assumptions (except (1))" extends from Θ to Θ⋄ ⊇ Θ̄; (7), (8) uniform constants → AppendixA_Thm2: Θ open bounded; Θd open bounded with closure Θ ⊆ Θd; (2)–(6) and the uniform bounds (7) c ≤ λ_i and (8) a•1 ⪯ J(ρθ) ⪯ b•1 (a, b, c > 0) on Θd; reason: (9) says every regularity assumption except (1), so also (7) and (8), holds on Θ⋄; this is what makes the statements on Θ̄ meaningful
--   - encoding: U, Ǔ ∈ PU(r) = U(r)/U(1), d_PU(U, U0) = min_α ‖U − U0 e^{iα}‖ (‖·‖ = ‖·‖∞) → U : Matrix.unitaryGroup (Fin r) ℂ; dPU U U0 = ⨅ α : ℝ, ‖U − exp(iα) • U0‖ with the operator norm of toEuclideanCLM; equality in PU(r) = PhaseEq (equal up to a phase); reason: dPU and PhaseEq are invariant under phases, so they are functions on PU(r); the infimum over the circle is attained, so ⨅ is the min
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
-- source:
--   arXiv:2605.03975v3, Lemma S5, SM p. 5 (PDF 13)

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace PurifMetrology

open Matrix

/-- **Lemma S5** (arXiv:2605.03975v3, SM p. 5, PDF 13).  Under Appendix A (1)–(9), for a fixed
basis `{H_i}` of traceless Hermitian operators: there is `L > 0` with
`J(ψ_{θ,φ})|_{φ=0} ⪯ L · 1` for every `Ǔ ∈ PU(r)` and every `θ ∈ Θ̄`. -/
theorem lemma_S5 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∃ L : ℝ, 0 < L ∧ ∀ Uc : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (L • (1 : Matrix (Fin m ⊕ Fin (r ^ 2 - 1)) (Fin m ⊕ Fin (r ^ 2 - 1)) ℝ) -
        qfim (purCFamily hrd lam e H Uc) (joinParam θ 0)).PosSemidef := by sorry

end PurifMetrology
