-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.compensated_path_matches_genuine_killed_driver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:52:26.646523+00:00
-- url     : https://prove2.me/submissions/69bcd66f-88a4-4be9-b574-a4430a9df205

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_87.hex_89.Thm_Kyprianou_Ch10_Grey_weighted_integrals_from_set_integrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max
import Theorems.hex_9c.hex_3f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_increment_kernel
import Theorems.hex_80.hex_46.Thm_Kyprianou_Ch10_LampertiRepair_encoded_killed_path_law_from_surviving_increment_measures
import Theorems.hex_26.hex_cc.Thm_Kyprianou_Ch10_LampertiRepair_compensated_encoded_path_has_genuine_increment_kernel
import Theorems.hex_e0.hex_11.Thm_Kyprianou_Ch10_LampertiRepair_genuine_product_killed_prefix_increment
import Theorems.hex_ef.hex_ec.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_candidate_equals_independent_product

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ η Γ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace η] [MeasurableSpace Γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Time → Ω → ℝ × ℝ)
    (hV : Measurable (fun u : Time × Ω => V u.1 u.2))
    (hMark : ∀ t w, (V t w).2 = 0 ∨ V t w = (0,1))
    (hSurv : ∀ a b : Time, a ≤ b → {w | (V b w).2 = 0} ⊆ {w | (V a w).2 = 0})
    (X : Levy.PositiveJumpPaths ξ) (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (Z : Levy.PositiveJumpPaths η) (hZ : Levy.HasLevyLaw Z)
    (Q : Measure Γ) [IsProbabilityMeasure Q] (κ : Γ → Mass) (hκ : Measurable κ)
    (hKill : Killing.HasExponentialKilling Q κ T.killing)
    (hRaw : ∀ d q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path d w))) ∂Z.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))))
    (x : ℝ) (hStart : ∀ᵐ w ∂P, V 0 w = (x,0))
    (hWork : ∀ (a q : Time), 0 < q → ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap
        (fun w : Ω => fun i : {i : Time // i ≤ a} => V i.1 w) inferInstance] A →
      let H (u : ℝ × Ω) :=
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
      (∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict A))) ∧
      (∀ t : ℝ, Integrable (fun w => H (t,w)) (P.restrict A)) ∧
      (∀ s ≥ (a : ℝ),
        (∫ w in A, H (s,w) - Mechanism.psi T q * (∫ t in (a : ℝ)..s, H (t,w)) ∂P) =
          ∫ w in A, H (a,w) ∂P)) :
    P.map (fun w t => V t w) = ((Z.law x).prod Q).map (fun p (t : Time) =>
      if (t : Mass) < κ p.2 then (Z.path t p.1,0) else (0,1)) := by
  let G (t : Time) (p : η × Γ) : ℝ × ℝ :=
    if (t : Mass) < κ p.2 then (Z.path t p.1,0) else (0,1)
  let μ (d : Time) := Measure.map (X.path d) ((X.law 0).restrict {w | (d : Mass) < ζ w})
  let P' := (Z.law x).prod Q
  letI := Z.probability x
  have hVc (t : Time) : Measurable (V t) := hV.comp (measurable_const.prodMk measurable_id)
  have hGc (t : Time) : Measurable (G t) :=
    (((Z.coordinate_measurable t).comp measurable_fst).prodMk measurable_const).piecewise
      (measurableSet_lt measurable_const (hκ.comp measurable_snd)) measurable_const
  have hGM (t : Time) (p : η × Γ) : (G t p).2 = 0 ∨ G t p = (0,1) := by
    by_cases h : (t : Mass) < κ p.2 <;> simp [G,h]
  have hμ (d : Time) : IsFiniteMeasure (μ d) := (Kyprianou.Ch10.LampertiRepair.actual_killed_increment_kernel X ζ hζ T hExp d).1
  have hInit : P.map (V 0) = P'.map (G 0) := by
    have h1 : ∀ᵐ w ∂Z.law x, Z.path 0 w = x :=
      (mem_ae_iff_prob_eq_one ((Z.coordinate_measurable 0) (measurableSet_singleton x))).mpr (Z.initial x)
    have h2 : ∀ᵐ z ∂Q, (0 : Mass) < κ z := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hκ)).mpr
      simpa using hKill (0 : Time)
    have hh1 := Measure.quasiMeasurePreserving_fst (μ := Z.law x) (ν := Q) |>.ae h1
    have hh2 := Measure.quasiMeasurePreserving_snd (μ := Z.law x) (ν := Q) |>.ae h2
    have hG0 : G 0 =ᵐ[P'] fun _ => (x,0) := by
      filter_upwards [hh1,hh2] with p hp hz
      have hz' : (0 : Mass) < κ p.2 := hz
      have hp' : Z.path 0 p.1 = x := hp
      simp [G,hz',hp']
    rw [Measure.map_congr hStart,Measure.map_congr hG0]
    simp
  change P.map (fun w t => V t w) = P'.map (fun p (t : Time) => G t p)
  refine Kyprianou.Ch10.LampertiRepair.encoded_killed_path_law_from_surviving_increment_measures P P' V G hVc hGc hMark hGM
    hInit μ hμ ?_ ?_
  · intro a b hab S hS B hB
    let obs (w : {r : Time // r ≤ a} → ℝ × ℝ) (i : S) := w ⟨i.1,hS i.1 i.2⟩
    have ho : Measurable obs := measurable_pi_lambda _ (fun i => measurable_pi_apply (⟨i.1,hS i.1 i.2⟩ : {r : Time // r ≤ a}))
    let A : Set Ω := (fun w => fun r : {r : Time // r ≤ a} => V r.1 w) ⁻¹' (obs ⁻¹' B)
    have hA : MeasurableSet[MeasurableSpace.comap
      (fun w : Ω => fun r : {r : Time // r ≤ a} => V r.1 w) inferInstance] A :=
      ⟨_,ho hB,rfl⟩
    exact Kyprianou.Ch10.LampertiRepair.compensated_encoded_path_has_genuine_increment_kernel P V hV hSurv X ζ hζ T hExp
      a b hab A hA (hWork a)
  · intro a b hab S hS B hB
    let obs (w : {r : Time // r ≤ a} → ℝ × ℝ) (i : S) := w ⟨i.1,hS i.1 i.2⟩
    have ho : Measurable obs := measurable_pi_lambda _ (fun i => measurable_pi_apply (⟨i.1,hS i.1 i.2⟩ : {r : Time // r ≤ a}))
    have hd : a + (b-a) = b := add_tsub_cancel_of_le hab
    have h := Kyprianou.Ch10.LampertiRepair.genuine_product_killed_prefix_increment Z hZ Q κ hκ T.killing hKill x a (b-a)
      (obs ⁻¹' B) (ho hB)
    change Measure.map (fun p => (G (a+(b-a)) p).1 - (G a p).1)
        (P'.restrict ({p | (fun i : S => G i.1 p) ∈ B} ∩ {p | (G (a+(b-a)) p).2 = 0})) =
      P' ({p | (fun i : S => G i.1 p) ∈ B} ∩ {p | (G a p).2 = 0}) •
        (Q {z | (↑(b-a) : Mass) < κ z} • Measure.map (Z.path (b-a)) (Z.law 0)) at h
    rw [hd,← Kyprianou.Ch10.LampertiRepair.actual_killed_candidate_equals_independent_product X ζ hζ T hExp Z Q κ hKill (b-a) (hRaw _)] at h
    exact h
