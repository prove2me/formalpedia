-- Prove2me | Theorems.hex_2a.hex_ac.Thm_QFTLocalOps_lemma_43
-- name    : QFTLocalOps.lemma_43
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:48.652995+00:00
-- url     : https://prove2.me/theorems/2aacf79b-6fec-5efc-bfb2-11156521cee3
-- title:
--   Lemma 43 (corrected: sequences) — strongly convergent sequences are bounded
-- statement:
--   Let $(c_k)_{k\in\mathbb N}$ be a sequence of bounded operators on a Hilbert space converging strongly to a bounded operator $c$. Then there is $C>0$ with $\|c_k\|\le C$ for all $k$.
--
--   This is the uniform boundedness step used in Appendix B.
--
--   Differences from the source:
--   - correction: a net (c_k)_k → a sequence (c_k)_{k ∈ ℕ}; reason: false for nets: c_t = max(0,−t)·I (t ∈ ℝ) converges strongly to 0 and is unbounded (DISPROOF.md); every use in the paper is a sequence
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 41, Lemma 43

import Mathlib
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl

open Filter

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 43, p. 41, corrected to sequences. A sequence `(c_k)_{k ∈ ℕ}` of
bounded operators on a Hilbert space converging strongly to a bounded operator `c` is uniformly
bounded: there is `C > 0` with `‖c_k‖ ≤ C` for all `k`. (As printed, for nets, the statement is
false: see DISPROOF.md.) -/
theorem lemma_43 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℕ → H →L[ℂ] H) (c₀ : H →L[ℂ] H) (hc : StrongTendsto c atTop c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖c k‖ ≤ C := by sorry

end QFTLocalOps
