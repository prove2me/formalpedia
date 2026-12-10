-- Prove2me | solution 1 for Mata2024.Bridges.independentFamilyLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:43:13.756686+00:00
-- url     : https://prove2.me/submissions/b8d05f0c-d24e-4cf4-b4a2-be1cb40f68ef

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω Γ I V : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace V]
    (P : Measure Ω) (Q : Measure Γ)
    (X : I → Ω → V) (Y : I → Γ → V)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hI : iIndepFun X P) (hJ : iIndepFun Y Q)
    (he : ∀ i, P.map (X i) = Q.map (Y i)) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y i ω) := by
  rw [hI.map_fun_eq_infinitePi_map hX,hJ.map_fun_eq_infinitePi_map hY]
  simp_rw [he]
