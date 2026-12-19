-- Prove2me | solution 1 for DerivativeChainContinuation.cubicSixthSharpChainRadius
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:39:24.073963+00:00
-- url     : https://prove2.me/submissions/f56208d1-d370-41b8-9ec0-eaf983f1d7dd

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_a5.hex_89.Thm_DerivativeChainContinuation_cubicSixthSharpChainRadius_of_normalized_chain
import Theorems.hex_ac.hex_70.Thm_DerivativeChainContinuation_sixth_complete_normalized_chain
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


theorem solution
    (q : Polynomial ℂ) (hq : q.Monic) (hdeg : q.natDegree=3)
    (o : ℂ) (R : ℝ) (hR : 0≤R) (hbound : ∀ x : ℂ,q.eval x=0 → ‖x-o‖≤R) :
    ∃ (z : Fin 18 → ℂ) (a b : ℂ),
      (∀ i,(derivative^[18-(i.val+1)] (q^6)).eval (z i)=0) ∧
      z 0=q.roots.sum/3 ∧ (∀ i : Fin 18, 12 ≤ i.val → z i=z 17) ∧ q.eval (z 17)=0 ∧
      ‖a‖=1 ∧ ‖b‖=1 ∧ (a*starRingEnd ℂ b).re=0 ∧
      Monotone (fun i => (a*z i).re) ∧ Monotone (fun i => (b*z i).re) ∧
      chainCost z≤((1+Real.sqrt 10)/3)*R :=
  cubicSixthSharpChainRadius_of_normalized_chain sixth_complete_normalized_chain q hq hdeg o R hR hbound
