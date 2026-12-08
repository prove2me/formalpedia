-- Prove2me | Theorems.hex_10.hex_ab.Thm_StabExtentRank_lemma_2_9
-- name    : StabExtentRank.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:44.599477+00:00
-- url     : https://prove2.me/theorems/10abbe09-3911-5989-83d9-e7b40b461db8
-- title:
--   Lemma 2.9 — Pauli postselection
-- statement:
--   Let $g$ be a signed Hermitian Pauli on $n$ qubits and $Q=(I-g)/2$. If $|s\rangle$ is a normalized stabilizer state, then either $Q|s\rangle=0$ or
--   $$Q|s\rangle=\lambda|t\rangle$$
--   for a normalized stabilizer state $|t\rangle$ and a scalar $\lambda$ with $|\lambda|\le1$.
--
--   This is the stabilizer measurement update; it keeps every projected term of a stabilizer decomposition a scaled stabilizer state.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 2.9, p. 8

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.9 (Pauli postselection; arXiv:2610.06819v1, p. 8). For a signed Hermitian Pauli `g`
and `Q = (I - g)/2`, if `s` is a normalized stabilizer state then `Q s` is zero or a scalar multiple
`λ t` of a normalized stabilizer state `t`, with `|λ| ≤ 1`. -/
theorem lemma_2_9 {n : ℕ} (g : Op n) (hg : IsSignedPauli g) (s : QState n)
    (hs : IsStabilizerState s) :
    pauliProj g *ᵥ s = 0 ∨
      ∃ (lam : ℂ) (t : QState n), IsStabilizerState t ∧ pauliProj g *ᵥ s = lam • t ∧
        ‖lam‖ ≤ 1 := by sorry

end StabExtentRank
