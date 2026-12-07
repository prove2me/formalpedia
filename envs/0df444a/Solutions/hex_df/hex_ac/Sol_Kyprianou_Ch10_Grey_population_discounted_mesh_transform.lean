-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_discounted_mesh_transform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:54.427234+00:00
-- url     : https://prove2.me/submissions/902e39ad-74a9-478f-9e75-17813d47c700

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_c5.hex_77.Thm_Kyprianou_Ch10_Grey_population_conditional_laplace
import Theorems.hex_87.hex_89.Thm_Kyprianou_Ch10_Grey_weighted_integrals_from_set_integrals
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hL : ∀ z t q : Time, laplace Y z t q = expNegMass (u t q).toNNReal (z : Mass))
    (x h δ : Time) :
    let G : ℕ → Time → Ω → Mass := Nat.rec (fun s w => expNegMass δ (Y.process s w))
      (fun _ g s w => expNegMass δ (Y.process s w) * g (s+h) w)
    let v : ℕ → Time := Nat.rec δ (fun _ a => δ + (u h a).toNNReal)
    ∀ n s A, MeasurableSet[naturalPast Y s] A →
      (∫⁻ w in A, G n s w ∂Y.law x) = ∫⁻ w in A, expNegMass (v n) (Y.process s w) ∂Y.law x := by
  let G : ℕ → Time → Ω → Mass := Nat.rec (fun s w => expNegMass δ (Y.process s w))
    (fun _ g s w => expNegMass δ (Y.process s w) * g (s+h) w)
  let v : ℕ → Time := Nat.rec δ (fun _ a => δ + (u h a).toNNReal)
  have hm (a : Time) : Measurable (expNegMass a) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hG (n : ℕ) (s : Time) : Measurable (G n s) := by
    induction n generalizing s with
    | zero => exact (hm δ).comp (Y.measurable_coordinate s)
    | succ n ih => exact ((hm δ).comp (Y.measurable_coordinate s)).mul (ih (s+h))
  have hMul (a b : Time) (z : Mass) : expNegMass a z * expNegMass b z = expNegMass (a+b) z := by
    by_cases hz : z = ⊤
    · simp [expNegMass,hz]
    · simp only [expNegMass,hz,if_false,NNReal.coe_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
  obtain ⟨hmono,hPast,hCoord⟩ := population_natural_past Y
  change ∀ n s A, MeasurableSet[naturalPast Y s] A →
    (∫⁻ w in A, G n s w ∂Y.law x) = ∫⁻ w in A, expNegMass (v n) (Y.process s w) ∂Y.law x
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s A hA
    let W := fun w => expNegMass δ (Y.process s w)
    have hW : Measurable[naturalPast Y s] W := (hm δ).comp (hCoord s s le_rfl)
    let F := fun w => expNegMass (v n) (Y.process (s+h) w)
    have hF : Measurable F := (hm _).comp (Y.measurable_coordinate _)
    have h₁ : (∫⁻ w in A, W w * G n (s+h) w ∂Y.law x) =
        ∫⁻ w in A, W w * F w ∂Y.law x :=
      weighted_integrals_from_set_integrals (Y.law x) (naturalPast Y s) (hPast s)
        (G n (s+h)) F W (hG n _) hF hW
        (fun B hB' => ih (s+h) B (hmono (show s ≤ s+h from le_self_add) B hB')) A hA
    let E := fun w => expNegMass (u h (v n)).toNNReal (Y.process s w)
    have hE : Measurable E := (hm _).comp (Y.measurable_coordinate _)
    have h₂ : (∫⁻ w in A, W w * F w ∂Y.law x) =
        ∫⁻ w in A, W w * E w ∂Y.law x :=
      weighted_integrals_from_set_integrals (Y.law x) (naturalPast Y s) (hPast s)
        F E W hF hE hW
        (fun B hB' => population_conditional_laplace Y T hB hM u hL x s h (v n) B hB') A hA
    have h₃ : (∫⁻ w in A, W w * E w ∂Y.law x) =
        ∫⁻ w in A, expNegMass (v (n+1)) (Y.process s w) ∂Y.law x :=
      lintegral_congr fun w => hMul _ _ _
    exact h₁.trans (h₂.trans h₃)
