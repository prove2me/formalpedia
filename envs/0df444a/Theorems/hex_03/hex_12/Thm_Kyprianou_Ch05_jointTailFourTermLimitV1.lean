-- Prove2me | Theorems.hex_03.hex_12.Thm_Kyprianou_Ch05_jointTailFourTermLimitV1
-- name    : Kyprianou.Ch05.jointTailFourTermLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:32:10.271986+00:00
-- url     : https://prove2.me/theorems/0312d1cc-99f7-4116-a949-5bb984884d90
-- title:
--   Joint tail inclusion-exclusion convergence
-- statement:
--   Joint tail inclusion-exclusion convergence
-- source:
--   Kyprianou (2006), Theorem 5.7, supporting lemma

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.jointTailFourTermLimitV1
    {I : Type} (l : Filter I) (p q r s : I → Real) (P Q R S : Real)
    (hp : Tendsto p l (nhds P)) (hq : Tendsto q l (nhds Q))
    (hr : Tendsto r l (nhds R)) (hs : Tendsto s l (nhds S)) :
    Tendsto (fun i => p i-q i-r i+s i) l (nhds (P-Q-R+S)) := by sorry
