-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.genuine_product_killed_prefix_increment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:15:56.823187+00:00
-- url     : https://prove2.me/submissions/bd71a9b8-0eee-495a-9158-23c1cfed3e94

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (Q : Measure ξ) [IsProbabilityMeasure Q] (ζ : ξ → Mass) (hζ : Measurable ζ)
    (k : Time) (hK : Killing.HasExponentialKilling Q ζ k)
    (x : ℝ) (s d : Time) (B : Set ({r : Time // r ≤ s} → ℝ × ℝ)) (hB : MeasurableSet B) :
    let V (t : Time) (p : Ω × ξ) : ℝ × ℝ :=
      if (t : Mass) < ζ p.2 then (X.path t p.1,0) else (0,1)
    let A := {p : Ω × ξ | (fun r : {r : Time // r ≤ s} => V r.1 p) ∈ B}
    let P := (X.law x).prod Q
    Measure.map (fun p => (V (s+d) p).1 - (V s p).1)
        (P.restrict (A ∩ {p | (V (s+d) p).2 = 0})) =
      P (A ∩ {p | (V s p).2 = 0}) •
        (Q {z | (d : Mass) < ζ z} • Measure.map (X.path d) (X.law 0)) := by
  let V (t : Time) (p : Ω × ξ) : ℝ × ℝ :=
    if (t : Mass) < ζ p.2 then (X.path t p.1,0) else (0,1)
  let F (w : Ω) (r : {r : Time // r ≤ s}) := X.path r.1 w
  let lift (f : {r : Time // r ≤ s} → ℝ) (r : {r : Time // r ≤ s}) : ℝ × ℝ := (f r,0)
  let E := F ⁻¹' (lift ⁻¹' B)
  let J (t : Time) := {z | (t : Mass) < ζ z}
  let A := {p : Ω × ξ | (fun r : {r : Time // r ≤ s} => V r.1 p) ∈ B}
  let D (w : Ω) := X.path (s+d) w - X.path s w
  let K (p : Ω × ξ) := (V (s+d) p).1 - (V s p).1
  let P := (X.law x).prod Q
  letI := X.probability x
  have hF : Measurable F := measurable_pi_lambda _ (fun r => X.coordinate_measurable r.1)
  have hlift : Measurable lift :=
    measurable_pi_lambda _ (fun r => (measurable_pi_apply r).prodMk measurable_const)
  have hE : MeasurableSet E := hF (hlift hB)
  have hJ (t : Time) : MeasurableSet (J t) := measurableSet_lt measurable_const hζ
  have hV (t : Time) : Measurable (V t) :=
    (((X.coordinate_measurable t).comp measurable_fst).prodMk measurable_const).piecewise
      (hJ t |>.preimage measurable_snd) measurable_const
  have hD : Measurable D := (X.coordinate_measurable (s+d)).sub (X.coordinate_measurable s)
  have hKM : Measurable K := (measurable_fst.comp (hV (s+d))).sub (measurable_fst.comp (hV s))
  have hRect (u : Time) (hu : s ≤ u) : A ∩ {p | (V u p).2 = 0} = E ×ˢ J u := by
    ext p
    have e : (V u p).2 = 0 ↔ (u : Mass) < ζ p.2 := by
      by_cases h : (u : Mass) < ζ p.2 <;> simp [V,h]
    change ((fun r : {r : Time // r ≤ s} => V r.1 p) ∈ B ∧ (V u p).2 = 0) ↔
      (lift (F p.1) ∈ B ∧ (u : Mass) < ζ p.2)
    rw [e]
    apply and_congr_left
    intro hu'
    have h := funext (fun r : {r : Time // r ≤ s} =>
      (show V r.1 p = lift (F p.1) r from if_pos
        ((ENNReal.coe_le_coe.mpr (r.2.trans hu)).trans_lt hu')))
    rw [h]
  have hFact : Q (J (s+d)) = Q (J s) * Q (J d) := by
    rw [show Q (J (s+d)) = _ from hK (s+d),show Q (J s) = _ from hK s,
      show Q (J d) = _ from hK d, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    push_cast
    ring
  change Measure.map K (P.restrict (A ∩ {p | (V (s+d) p).2 = 0})) =
    P (A ∩ {p | (V s p).2 = 0}) • (Q (J d) • Measure.map (X.path d) (X.law 0))
  rw [hRect _ le_self_add,hRect _ le_rfl]
  ext C hC
  rw [Measure.map_apply hKM hC, Measure.restrict_apply (hKM hC),
    Measure.smul_apply,Measure.smul_apply,Measure.map_apply (X.coordinate_measurable d) hC]
  have e : (K ⁻¹' C) ∩ (E ×ˢ J (s+d)) = (E ∩ D ⁻¹' C) ×ˢ J (s+d) := by
    ext p
    by_cases h : p.2 ∈ J (s+d)
    · have h' : (s : Mass) < ζ p.2 := (ENNReal.coe_le_coe.mpr le_self_add).trans_lt h
      have hh : K p = D p.1 := by rw [show K p = (V (s+d) p).1 - (V s p).1 from rfl,
        show V (s+d) p = _ from if_pos h, show V s p = _ from if_pos h']
      simp only [mem_inter_iff,mem_preimage,mem_prod,hh,h,and_true]
      exact and_comm
    · simp [h]
  rw [e,show P = _ from rfl, Measure.prod_prod,Measure.prod_prod]
  have hi : IndepFun F D (X.law x) := hX.2.2 x s d
  have hI := hi.measure_inter_preimage_eq_mul (lift ⁻¹' B) C (hlift hB) hC
  change X.law x (E ∩ D ⁻¹' C) = X.law x E * X.law x (D ⁻¹' C) at hI
  have hDlaw : X.law x (D ⁻¹' C) = X.law 0 ((X.path d) ⁻¹' C) := by
    rw [← Measure.map_apply hD hC, show (X.law x).map D = _ from hX.2.1 x s d,
      Measure.map_apply (X.coordinate_measurable d) hC]
  rw [hI,hDlaw,hFact]
  simp only [smul_eq_mul]
  ac_rfl
