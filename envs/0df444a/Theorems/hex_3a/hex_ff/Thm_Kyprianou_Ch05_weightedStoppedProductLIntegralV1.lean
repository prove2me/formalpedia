-- Prove2me | Theorems.hex_3a.hex_ff.Thm_Kyprianou_Ch05_weightedStoppedProductLIntegralV1
-- name    : Kyprianou.Ch05.weightedStoppedProductLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:35:00.227017+00:00
-- url     : https://prove2.me/theorems/3aff0a6d-e767-4afd-b02e-37b47993fcb7
-- title:
--   weightedStoppedProductLIntegralV1
-- statement:
--   Integrate a measurable stopped mark weight times a future-path kernel using the joint product law and Tonelli.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.weightedStoppedProductLIntegralV1
    {Omega A B : Type} [MeasurableSpace Omega] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Omega → A) (V : Omega → B) (nu : Measure B) [IsProbabilityMeasure nu]
    (hI : AEMeasurable I P) (hV : AEMeasurable V P)
    (hMap : P.map (fun w => (I w,V w)) = (P.map I).prod nu)
    (W : A → ENNReal) (K : A × B → ENNReal)
    (hW : Measurable W) (hK : Measurable K) :
    (∫⁻ w, W (I w)*K (I w,V w) ∂P) =
      ∫⁻ a, W a * (∫⁻ b, K (a,b) ∂nu) ∂(P.map I) := by sorry
