-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.two_le_ordP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:54.945497+00:00
-- url     : https://prove2.me/submissions/2574df6e-8d15-4d04-a87e-a902b9b8be50

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution {p : ℕ} (hc : N.cls p = PrimeClass.inertClass ∨ N.cls p = PrimeClass.signal)
    (h : ¬ (N.cls p = PrimeClass.inertClass ∧ N.hP p = 0)) : 2 ≤ N.ordP p := by
  unfold ordP
  rcases hc with hc | hc
  · rw [if_neg (by rw [hc]; decide)]
    have h0 : N.hP p ≠ 0 := fun e => h ⟨hc, e⟩
    have h1 : addOrderOf (N.hP p) ≠ 1 := fun e => h0 (AddMonoid.addOrderOf_eq_one_iff.1 e)
    have h2 := addOrderOf_pos (N.hP p)
    omega
  · rw [if_pos hc]
    have h2 := addOrderOf_pos (2 • N.hP p)
    omega
end Formalism.L2.DIV.NumDatum
