-- Prove2me | solution 1 for Kyprianou.Ch05.iIndepFunLiftProductFstAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:49.196527+00:00
-- url     : https://prove2.me/submissions/a3fe7488-c5c1-4654-aa5d-9f7d8054fc94

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega Lambda iota : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    [Fintype iota] (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : iota → Omega → ℝ) (hF : ∀ i, AEMeasurable (F i) P)
    (hIndep : iIndepFun F P) :
    iIndepFun (fun i (p : Omega × Lambda) => F i p.1) (P.prod Q)  := by
  classical
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hmap (f : Omega → ℝ) (hf : AEMeasurable f P) :
      (P.prod Q).map (fun p : Omega × Lambda => f p.1) = P.map f := by
    change (P.prod Q).map (f ∘ Prod.fst) = P.map f
    rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable, hp.map_eq]
    rw [hp.map_eq]
    exact hf
  have hpi : AEMeasurable (fun w : Omega => fun i : iota => F i w) P :=
    aemeasurable_pi_lambda _ hF
  have hmapPi :
      (P.prod Q).map (fun p : Omega × Lambda => fun i : iota => F i p.1) =
      P.map (fun w : Omega => fun i : iota => F i w) := by
    change (P.prod Q).map ((fun w : Omega => fun i : iota => F i w) ∘ Prod.fst) = _
    rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable, hp.map_eq]
    rw [hp.map_eq]
    exact hpi
  have hB : ∀ i, AEMeasurable (fun p : Omega × Lambda => F i p.1) (P.prod Q) :=
    fun i => (hF i).comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  apply (iIndepFun_iff_map_fun_eq_pi_map hB).2
  calc
    _ = P.map (fun w : Omega => fun i : iota => F i w) := hmapPi
    _ = Measure.pi (fun i => P.map (F i)) := (iIndepFun_iff_map_fun_eq_pi_map hF).1 hIndep
    _ = _ := by
      congr 1
      funext i
      exact (hmap (F i) (hF i)).symm
