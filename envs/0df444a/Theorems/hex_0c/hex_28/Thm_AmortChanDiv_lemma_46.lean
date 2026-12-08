-- Prove2me | Theorems.hex_0c.hex_28.Thm_AmortChanDiv_lemma_46
-- name    : AmortChanDiv.lemma_46
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:36.283242+00:00
-- url     : https://prove2.me/theorems/0c283b00-c52f-5cdc-a026-e3a95b2e72f8
-- title:
--   Lemma 46 — generalized Fuchs–van de Graaf inequality for trace-class operators
-- statement:
--   For positive semi-definite trace-class operators $A,B$ on a separable complex Hilbert space: $\|A-B\|_1^2+4\|A^{1/2}B^{1/2}\|_1^2\le(\operatorname{Tr}[A+B])^2$ (B2).
--
--   Differences from the source:
--   - encoding: trace norms and traces of trace-class operators (real numbers) → values in [0, ∞] (ENNReal): traceNorm = Tr|T|, posTrace = sup over finite orthonormal families of Σ Re⟨v_i, T v_i⟩; reason: all terms are finite under the hypotheses, so the inequality is the same
--   - encoding: positive semi-definite trace-class operators on a separable Hilbert space → A, B : H →L[ℂ] H with 0 ≤ A, 0 ≤ B (Loewner order), IsTraceClass, [SeparableSpace H]; reason: trace-class operators are bounded
-- source:
--   arXiv:1808.01498v2, Lemma 46, p. 49

import Mathlib
import Definitions.hex_fc.hex_4d.Def_AmortChanDiv_TraceClass

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace AmortChanDiv

/-- **Lemma 46** ([70], generalized Fuchs–van de Graaf inequality, p. 49). For positive
semi-definite trace-class operators `A`, `B` on a separable Hilbert space,
`‖A − B‖₁² + 4 ‖A^{1/2} B^{1/2}‖₁² ≤ (Tr[A + B])²` (B2). -/
theorem lemma_46 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAtc : IsTraceClass A) (hBtc : IsTraceClass B) :
    traceNorm (A - B) ^ 2 + 4 * traceNorm (CFC.sqrt A * CFC.sqrt B) ^ 2 ≤ posTrace (A + B) ^ 2 := by sorry

end AmortChanDiv
