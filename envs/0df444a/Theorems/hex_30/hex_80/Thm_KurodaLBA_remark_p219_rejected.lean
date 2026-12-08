-- Prove2me | Theorems.hex_30.hex_80.Thm_KurodaLBA_remark_p219_rejected
-- name    : KurodaLBA.remark_p219_rejected
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:55.122544+00:00
-- url     : https://prove2.me/theorems/30802fc0-9382-5a22-aa05-adf4610678dd
-- title:
--   Remark (Section 2, p. 219): the language rejected by M is L(M, ω) ∪ L(M, L, Σ) ∪ L(M, R, Σ ∖ Φ) (corrected: Σ′ = complement of Φ)
-- statement:
--   For every linear-bounded automaton $M$ with states $\Sigma$ and final states $\Phi$, the language rejected by $M$ is the union of $L(M,\omega)$, $L(M,L,\Sigma)$ and $L(M,R,\Sigma\setminus\Phi)$. In general the rejected language is not disjoint from the accepted language (some linear-bounded automaton both accepts and rejects some string). If $M$ is deterministic, the language rejected by $M$ is the complement of the language accepted by $M$ in the free semigroup $V^*$ over the vocabulary $V$ of $M$.
--
--   Differences from the source:
--   - correction: L(M, R, Σ′) 'where Σ′ is the complement of Σ' → L(M, R, Φᶜ), the complement of the final states Φ; reason: typo: the complement of Σ (all states) is empty, making L(M, R, Σ′) = ∅; rejection is defined on p. 209 as ending 'off the right end of the tape in a nonfinal state', so Σ′ is the complement of Φ in Σ
--   - encoding: 'In general it is not disjoint from the language L(M) accepted by M' → ∃ a finite vocabulary Δ and an automaton N over Δ with ¬ Disjoint N.rejected N.accepted; reason: 'in general not disjoint' asserts that disjointness can fail, i.e. it fails for some automaton
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
-- source:
--   Kuroda, Inform. Control 7 (1964), Remark (Section 2, p. 219): the language rejected by M, p. 219

import Mathlib
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA
import Definitions.hex_6d.hex_cd.Def_KurodaLBA_ExitLang

namespace KurodaLBA

/-- Remark (Section 2, p. 219), Kuroda, Inform. Control 7 (1964) — the language rejected by `M`
(corrected: `Σ'` is the complement of the final states `Φ`): it is the union of `L(M, ω)`,
`L(M, L, Σ)` and `L(M, R, Σ ∖ Φ)`; in general it is not disjoint from the language accepted by
`M` (some automaton both accepts and rejects some string); if `M` is deterministic it is the
complement in `Γ*` of the language accepted by `M`. -/
theorem remark_p219_rejected {Γ : Type} [Fintype Γ] (M : LBA Γ) :
    M.rejected = M.omegaLang ⊔ M.exitLang .L Set.univ ⊔ M.exitLang .R M.finalᶜ ∧
      (∃ (Δ : Type) (_ : Fintype Δ) (N : LBA Δ), ¬ Disjoint N.rejected N.accepted) ∧
      (M.Deterministic → M.rejected = M.acceptedᶜ) := by sorry

end KurodaLBA
