-- Prove2me | Theorems.hex_28.hex_36.Thm_DerivativeChainContinuation_sixth12_initial_coefficient_bounds
-- name    : DerivativeChainContinuation.sixth12_initial_coefficient_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:08:55.729576+00:00
-- url     : https://prove2.me/theorems/283669c2-c8ea-4751-b177-f57ef223a43e
-- title:
--   Initial inverse-graph coefficient bounds for sixth-power row 12
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{4}$. Then
--
--   $$
--   \left(\left(\operatorname{sixth12AlphaLower}\!\left(i\right) < \left(\operatorname{sixth12InverseCoefficients}\!\left(i, 0\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(\operatorname{sixth12InverseCoefficients}\!\left(i, 0\right) + \frac{1}{100000000}\right) < \operatorname{sixth12AlphaUpper}\!\left(i\right)\right) \land \left(\left(\operatorname{sixth12SlopeLower}\!\left(i\right) < \left(\left(-\operatorname{sixth12InverseCoefficients}\!\left(i, 1\right)\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(-\operatorname{sixth12InverseCoefficients}\!\left(i, 1\right)\right) + \frac{1}{100000000}\right) < \operatorname{sixth12SlopeUpper}\!\left(i\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth12AlphaLower`, `DerivativeChainContinuation.sixth12AlphaUpper`, `DerivativeChainContinuation.sixth12InverseCoefficients`, `DerivativeChainContinuation.sixth12SlopeLower`, `DerivativeChainContinuation.sixth12SlopeUpper` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficients.lean, lines 4-29, SHA-256 771a071f799931c28b414eae28a3207d35a629bb4143d98109f65538dfef577c. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_c0.hex_b2.Def_DerivativeChainContinuation_Sixth12GraphCoefficientDefs
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth12_initial_coefficient_bounds (i : Fin 4) :
    sixth12AlphaLower i<sixth12InverseCoefficients i 0-1/100000000 ∧
    sixth12InverseCoefficients i 0+1/100000000<sixth12AlphaUpper i ∧
    sixth12SlopeLower i< -sixth12InverseCoefficients i 1-1/100000000 ∧
    -sixth12InverseCoefficients i 1+1/100000000<sixth12SlopeUpper i := by sorry
