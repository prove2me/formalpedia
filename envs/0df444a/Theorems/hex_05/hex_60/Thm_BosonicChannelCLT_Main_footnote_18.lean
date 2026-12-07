-- Prove2me | Theorems.hex_05.hex_60.Thm_BosonicChannelCLT_Main_footnote_18
-- name    : BosonicChannelCLT.Main.footnote_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:54.023452+00:00
-- url     : https://prove2.me/theorems/05603693-8245-5cdf-9f7b-efc1b0d2a540
-- title:
--   Footnote [18] — the span of coherent states is dense in the trace class
-- statement:
--   Let $T$ be a trace-class operator on the single-mode Fock space. For every $\varepsilon>0$ there are finitely many coefficients $c_i\in\mathbb C$ and amplitudes $\alpha_i\in\mathbb C$ such that
--   $$\Big\|T-\sum_i c_i\,|\alpha_i\rangle\langle\alpha_i|\Big\|_1<\varepsilon .$$
--   In other words, the linear span of the coherent-state projectors is dense in $\mathcal T(\mathcal H)$ in trace norm.
--
--   The proof of Theorem 1 uses this density, together with the uniform bound $\|\mathcal N^{\boxplus n}\|\le1$, to reduce convergence on all inputs to convergence on coherent states. Footnote [14] uses it the same way.
--
--   **Formalization Note** The footnote's own argument establishes Hilbert–Schmidt density. The claim stated, and the one used in the proof, is trace-norm density; that is the claim formalized here.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, footnote [18], pp. 6–7 (claim used in the proof of Theorem 1, p. 7)

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Footnote [18]** (arXiv:2605.16782v1, footnote [18], pp. 6–7; used in the proof of Theorem 1,
p. 7). The linear span of the coherent-state projectors `|α⟩⟨α|`, `α ∈ ℂ`, is dense in the
trace-class operators in trace norm. -/
theorem footnote_18 (T : Matrix ℕ ℕ ℂ) (hT : IsTraceClass T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (c : ℕ → ℂ) (α : ℕ → ℂ),
      traceNorm (T - ∑ i ∈ s, c i • coh (α i)) < ENNReal.ofReal ε := by sorry

end BosonicChannelCLT.Main
