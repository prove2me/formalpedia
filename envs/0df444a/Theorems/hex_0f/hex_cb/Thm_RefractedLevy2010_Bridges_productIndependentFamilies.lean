-- Prove2me | Theorems.hex_0f.hex_cb.Thm_RefractedLevy2010_Bridges_productIndependentFamilies
-- name    : RefractedLevy2010.Bridges.productIndependentFamilies
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:18:44.269946+00:00
-- url     : https://prove2.me/theorems/0fcb496c-92ce-5ff6-a6c6-858e898643b9
-- title:
--   Pair independent finite families on a product space
-- statement:
--   Pair independent finite families on a product space.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.productIndependentFamilies {Ω Ω' I E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace F] [Fintype I]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : I → Ω → E) (Y : I → Ω' → F)
    (hmX : ∀ i, Measurable (X i)) (hmY : ∀ i, Measurable (Y i))
    (hX : iIndepFun X P) (hY : iIndepFun Y Q) :
    iIndepFun (fun i (ω : Ω × Ω') => (X i ω.1,Y i ω.2)) (P.prod Q)  := by sorry
