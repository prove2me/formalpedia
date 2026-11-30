-- Prove2me | Theorems.hex_22.hex_82.Thm_Kyprianou_Ch06_baxterFromSignedLogAndLadderRatio
-- name    : Kyprianou.Ch06.baxterFromSignedLogAndLadderRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:33:30.005494+00:00
-- url     : https://prove2.me/theorems/22820fcc-64ed-59db-86cb-fff6eba9c8f2
-- title:
--   Baxter identity from signed logarithm and first ladder ratio
-- statement:
--   Cancel the zero-epoch normalisation between the ladder renewal ratio and the signed Spitzer logarithm.
-- source:
--   Kyprianou (2006), Exercises 6.8–6.9

import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem baxterFromSignedLogAndLadderRatio {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (G : Omega → Nat) (hG : Measurable G) (N : Omega → WithTop Nat)
    (rho : ENNReal) (hr0 : 0<rho) (hr1 : rho<1) (hRho : rho=P {w | G w=0})
    (q : Real) (hq : 0≤q) (hq1 : q<1)
    (hRatio : ∀ (s theta : Real), 0<s → s<1 →
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      (↑rho.toReal:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P))
    (hLog : ∀ (s theta : Real), 0<s → s≤1 →
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      Complex.exp (-(∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(↑(P {w | 0<S (n+1) w}).toReal:Complex) -
        (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*(∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P))))) :
    ∀ (s theta : Real), 0<s → s<1 →
      (1:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P) =
      Complex.exp (∑' n : Nat, (↑((q*s)^(n+1)/(n+1:Real)):Complex)*(∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P)) := by
  sorry
end Kyprianou.Ch06
