-- Prove2me | Theorems.hex_10.hex_54.Thm_PerfCompQPS_soundness_qip2
-- name    : PerfCompQPS.soundness_qip2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:44.15498+00:00
-- url     : https://prove2.me/theorems/10543584-614c-5fd8-9dfc-f0cc97e970c0
-- title:
--   Soundness threshold for QIP(2): QIP(2)[2/3, 1/3] ⊆ QIP(2)[1, s⋆] with s⋆ = ½(1 + (1+√2)/√6) < 0.993
-- statement:
--   For every admissible gate set $G$, $\mathrm{QIP}(2)[2/3,1/3]\subseteq\mathrm{QIP}(2)[1,s_\star]$ with $s_\star=\tfrac12\big(1+\tfrac{1+\sqrt2}{\sqrt6}\big)$; moreover $s_\star<0.993$ and $s_\star=g_{\mathrm{inward}}(g_{\mathrm{EPR}}(1/3))$.
--
--   Differences from the source:
--   - generalization: QIP(2)[2/3, 1/3] ⊆ QIP(2)_1 with soundness s⋆ < 0.993 → the same, plus the conjunct s⋆ = g_inward(g_EPR(1/3)); reason: the identity is the paper's own computation (p. 4, p. 16); dropping the conjunct gives the printed statement
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
--   - encoding: message and private registers whose sizes may change along the interaction (footnote 11); intermediate verifier measurements (Protocol 1, step 2.2) → one fixed-width register (M, W) padded with |0⟩ qubits; unitary verifier circuits and one final measurement of an output wire; reason: padding is the paper's own footnote 12, and deferring measurements to the end is standard; the classes and the acceptance probabilities are unchanged
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Soundness threshold s⋆ for QIP(2) (Section 1.1, PDF 3), p. 3

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Section 1.1 (p. 3): from completeness `2/3` and soundness `1/3`, the QIP(2) transformation gives
perfect completeness and soundness `s⋆ = ½(1 + (1 + √2)/√6) < 0.993`, and
`s⋆ = g_inward(g_EPR(1/3))` (p. 4, p. 16). -/
theorem soundness_qip2 :
    (∀ G : GateSet, IsAdmissibleGateSet G → QIP2 G (2 / 3) (1 / 3) ⊆ QIP2 G 1 sStar) ∧
    sStar < (0.993 : ℝ) ∧ sStar = gInward (gEPR (1 / 3)) := by sorry

end PerfCompQPS
