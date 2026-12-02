-- Prove2me | Theorems.hex_20.hex_50.Thm_HKOT23_TraceMoments_operator_tail_of_integrable_trace_moment
-- name    : HKOT23.TraceMoments.operator_tail_of_integrable_trace_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:40:15.789414+00:00
-- url     : https://prove2.me/theorems/2050af88-fe0d-59c5-b9fb-3b434422121f
-- title:
--   An operator-norm tail bound from an integrable even trace moment
-- statement:
--   Let $\mu$ be a finite measure, let $d\ge1$, and let $A$ be a matrix-valued function with $A(\omega)\in M_d(\mathbb C)$ Hermitian for every $\omega$. Let $p\in\mathbb N$ and suppose $\omega\mapsto\operatorname{Re}\operatorname{tr}(A(\omega)^{2p})$ is integrable. For every $t>0$,
--   $$\mu\{\omega:\|A(\omega)\|_{\mathrm{op}}>t\}\le\frac{\int\operatorname{Re}\operatorname{tr}(A(\omega)^{2p})\,d\mu(\omega)}{t^{2p}}.$$
--   The measure in the conclusion is its real-valued evaluation.
--
--   This is the trace-moment Markov step used to obtain operator-error probabilities.
-- source:
--   Local proved source: [Solutions/HKOT23GeneralMomentMarkov.lean, lines 9–27](/home/krivi/internship/lean/Solutions/HKOT23GeneralMomentMarkov.lean:9) (source module Solutions.HKOT23GeneralMomentMarkov). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Mathlib
import Theorems.hex_52.hex_f4.Thm_HKOT23_TraceMoments_even_trace_bounds
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.TraceMoments
end HKOT23.TraceMoments
open HKOT23.TraceMoments

theorem HKOT23.TraceMoments.operator_tail_of_integrable_trace_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (p : ℕ) (hI : Integrable (fun x => (Matrix.trace ((A x)^(2*p))).re) μ)
    (t : ℝ) (ht : 0 < t) :
    μ.real {x | t < ‖A x‖} ≤ (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ)/t^(2*p) := by sorry
