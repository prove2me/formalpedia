-- Prove2me | solution 1 for Kyprianou.Ch02.prmKLSFiniteVectorShiftCountLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T18:14:15.423748+00:00
-- url     : https://prove2.me/submissions/e2db3806-a2fb-4473-a04b-17aa44367889

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Theorems.hex_a3.hex_59.Thm_Kyprianou_Ch02_prmKLSTimeShiftedWindowCountLawV1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (n : ℕ) (C : Fin n → Set ℝ)
    (hC : ∀ i, MeasurableSet (C i))
    (hfinite : ∀ i, ν (C i) < ⊤)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (s t : ℝ≥0) :
    P.map (fun (ω : Ω) (i : Fin n) =>
      N.N ω (Set.Ioc (s : ℝ) ((s + t : ℝ≥0) : ℝ) ×ˢ C i)) =
    P.map (fun (ω : Ω) (i : Fin n) =>
      N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ C i)) := by
  classical
  let A : Fin n → Set (ℝ × ℝ) := fun i =>
    Set.Ioc (s : ℝ) ((s + t : ℝ≥0) : ℝ) ×ˢ C i
  let B : Fin n → Set (ℝ × ℝ) := fun i =>
    Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ C i
  have hmA : ∀ i, MeasurableSet (A i) :=
    fun i => measurableSet_Ioc.prod (hC i)
  have hmB : ∀ i, MeasurableSet (B i) :=
    fun i => measurableSet_Ioc.prod (hC i)
  have hdA : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (hdisj hij) hp.2 hq.2
  have hdB : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (hdisj hij) hp.2 hq.2
  have hiA : iIndepFun (fun i ω => N.N ω (A i)) P :=
    N.independent_disjoint A hmA hdA
  have hiB : iIndepFun (fun i ω => N.N ω (B i)) P :=
    N.independent_disjoint B hmB hdB
  have hma : ∀ i, AEMeasurable (fun ω => N.N ω (A i)) P :=
    fun i => (N.measurable_eval (hmA i)).aemeasurable
  have hmb : ∀ i, AEMeasurable (fun ω => N.N ω (B i)) P :=
    fun i => (N.measurable_eval (hmB i)).aemeasurable
  change P.map (fun ω i => N.N ω (A i)) =
    P.map (fun ω i => N.N ω (B i))
  calc
    P.map (fun ω i => N.N ω (A i)) =
        Measure.pi (fun i => P.map (fun ω => N.N ω (A i))) :=
      (iIndepFun_iff_map_fun_eq_pi_map hma).1 hiA
    _ = Measure.pi (fun i => P.map (fun ω => N.N ω (B i))) := by
      congr 1
      funext i
      exact Kyprianou.Ch02.prmKLSTimeShiftedWindowCountLawV1
        P ν N (C i) (hC i) (hfinite i) s t
    _ = P.map (fun ω i => N.N ω (B i)) :=
      ((iIndepFun_iff_map_fun_eq_pi_map hmb).1 hiB).symm
