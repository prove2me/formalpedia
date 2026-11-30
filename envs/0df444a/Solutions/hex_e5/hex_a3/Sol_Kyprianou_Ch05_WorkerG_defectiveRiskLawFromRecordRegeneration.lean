-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveRiskLawFromRecordRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:49.465178+00:00
-- url     : https://prove2.me/submissions/85aa91d8-b75c-4db9-88dd-e5f30edb53de

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_72.hex_db.Thm_Kyprianou_Ch05_WorkerG_defectiveRecordKernelFromLiveCells
import Theorems.hex_60.hex_bf.Thm_Kyprianou_Ch05_WorkerG_defectiveRecordPairLawOfRegeneration
import Theorems.hex_c3.hex_5c.Thm_Kyprianou_Ch05_WorkerG_finiteRecordJointEvent
import Theorems.hex_82.hex_23.Thm_Kyprianou_Ch05_WorkerG_finiteLiveRecordIndex
import Theorems.hex_54.hex_11.Thm_Kyprianou_Ch05_WorkerG_liveRecordMassOfMarginal
import Theorems.hex_01.hex_bf.Thm_Kyprianou_Ch05_WorkerG_liveRecordCrossingCellsDisjoint

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (F : Measure ℝ) [IsProbabilityMeasure F]
    (r : ENNReal) (hr : r < 1)
    (T : ℕ → Ω → NNReal) (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hmD : ∀ n, MeasurableSet (D n))
    (hD0 : D 0 = univ) (hAnti : Antitone D) (hS0 : S 0 =ᵐ[P] fun _ => 0)
    (hAdd : ∀ n, S (n+1) =ᵐ[P.restrict (D (n+1))]
      fun w => S n w + J n w)
    (hStep : ∀ n,
      (P.restrict (D (n+1))).map (fun w => (S n w, J n w)) =
      (r • (P.restrict (D n)).map (S n)).prod F)
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => S n w))
    (hGeom : ∀ᵐ w ∂P,
      (∀ n, Y (T n w) w = S n w) ∧
      (∀ n, w ∈ D (n+1) → T n w < T (n+1) w ∧
        ∀ t, t < T (n+1) w → Y t w ≤ S n w) ∧
      (∀ n, w ∈ D n → w ∉ D (n+1) → ∀ t, Y t w ≤ S n w))
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by
  classical
  let Ap := A ∩ Ioi (0 : ℝ)
  let E : Set Ω := {w | PassageFinite Y (fun _ => ⊤) x w ∧
    passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
    x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B}
  obtain ⟨hMarginal,hPair⟩ :=
    Kyprianou.Ch05.WorkerG.defectiveRecordPairLawOfRegeneration P F r S J D hmS hmJ hD0 hS0 hAdd hStep
  have hMass := Kyprianou.Ch05.WorkerG.liveRecordMassOfMarginal P r F D S hmS hMarginal
  have hN := Kyprianou.Ch05.WorkerG.finiteLiveRecordIndex P r hr D hD0 hAnti hMass
  have hAddAll : ∀ᵐ w ∂P, ∀ n, w ∈ D (n+1) →
      S (n+1) w = S n w + J n w := by
    rw [ae_all_iff]
    exact fun n => (ae_restrict_iff' (hmD (n+1))).mp (hAdd n)
  have hUnion : E =ᵐ[P] ⋃ n : ℕ, ({w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ Ap ∧ x-S n w ∈ B} ∩ D (n+1)) := by
    filter_upwards [hN,hS0,hMono,hGeom,hAddAll] with w hw hs hm hg hadd
    obtain ⟨N,hNw⟩ := hw
    have hNlive : w ∈ D N := (hNw N).2 le_rfl
    have hNdead : w ∉ D (N+1) := fun h => by have := (hNw (N+1)).1 h; omega
    have hPath := Kyprianou.Ch05.WorkerG.finiteRecordJointEvent Y w (fun n => T n w) (fun n => S n w)
      N x hx hs hg.1 (fun n hn => (hg.2.1 n ((hNw (n+1)).2 (by omega))).1)
      (fun n hn => (hg.2.1 n ((hNw (n+1)).2 (by omega))).2)
      (hg.2.2 N hNlive hNdead) A B
    apply propext
    change _ ↔ w ∈ ⋃ n : ℕ, ({w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ Ap ∧ x-S n w ∈ B} ∩ D (n+1))
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨n,hn,hlo,hhi,ha,hb⟩ := hPath.mp h
      have hd : w ∈ D (n+1) := (hNw (n+1)).2 (by omega)
      have he := hadd n hd
      refine ⟨n, ⟨⟨⟨?_,hlo⟩, ?_,hb⟩,hd⟩⟩
      · have h := hm (show 0 ≤ n by omega)
        change S 0 w ≤ S n w at h
        simpa [hs] using h
      · change J n w-(x-S n w) ∈ A ∩ Ioi 0
        have heq : J n w-(x-S n w) = S (n+1) w-x := by linarith
        rw [heq]
        exact ⟨ha,sub_pos.mpr hhi⟩
    · rintro ⟨n,⟨⟨hlo,ha,hb⟩,hd⟩⟩
      have hn : n < N := by have := (hNw (n+1)).1 hd; omega
      have he := hadd n hd
      have hapos : 0 < J n w-(x-S n w) := ha.2
      apply hPath.mpr
      refine ⟨n,hn,hlo.2,by linarith,?_,hb⟩
      have heq : S (n+1) w-x = J n w-(x-S n w) := by linarith
      rw [heq]
      exact ha.1
  have hDisj := Kyprianou.Ch05.WorkerG.liveRecordCrossingCellsDisjoint P D S J hmD hMono hAdd
    x Ap B (show Ap ⊆ Ioi 0 from inter_subset_right)
  have hK := Kyprianou.Ch05.WorkerG.defectiveRecordKernelFromLiveCells P F r S J (fun n => D (n+1))
    hmS hmJ (fun n => hmD (n+1)) hPair x Ap B
    (hA.inter measurableSet_Ioi) hB inter_subset_right E hUnion hDisj
  rw [hK]
  congr 1
  unfold renewalJointKernel
  apply lintegral_congr
  intro v
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hpos : 0 < z-(x-v) := sub_pos.mpr hz
  simp [Ap, hpos]
