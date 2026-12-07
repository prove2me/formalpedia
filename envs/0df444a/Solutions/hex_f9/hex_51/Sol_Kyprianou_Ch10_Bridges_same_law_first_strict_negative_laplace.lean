-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.same_law_first_strict_negative_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:41.698802+00:00
-- url     : https://prove2.me/submissions/8dcbd760-69da-439e-9ff8-1b00fa0fba7e

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform
import Theorems.hex_c4.hex_8b.Thm_Kyprianou_Ch10_Bridges_actual_reflected_levy_model
import Theorems.hex_6a.hex_59.Thm_Kyprianou_Ch10_Bridges_reflected_first_hitting_matches_negative_entry
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_e1.hex_81.Thm_Kyprianou_Ch10_Grey_positive_root_equals_right_inverse

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (x q : Time) (hq : 0 < q) :
    (∫⁻ w, expNegMass q (Levy.firstStrictNegative X.path w) ∂X.law (x : ℝ)) =
      expNegMass (Progeny.rightInverse (Mechanism.psi T) q).toNNReal (x : Mass) := by
  let P := X.law (x : ℝ)
  letI : IsProbabilityMeasure P := X.probability _
  obtain ⟨F,L,_,hZ,hψ⟩ := Kyprianou.Ch10.Bridges.actual_reflected_levy_model X T hX hL hk (x : ℝ)
  have hnd : ¬ (∀ᵐ w ∂P, Antitone (fun t => L.X t w)) := by
    intro h
    obtain ⟨b,hb⟩ := eventually_atTop.mp (hg.eventually_gt_atTop 0)
    let θ : Time := max b 1
    have hp := hb θ (le_max_left _ _)
    have hl := (L.laplace 1 (θ : ℝ) θ.coe_nonneg).2
    change (∫ w, Real.exp ((θ : ℝ) * L.X 1 w) ∂P) = Real.exp ((1 : ℝ) * L.ψ (θ : ℝ)) at hl
    rw [hψ θ,one_mul] at hl
    have ht : (∫ w, Real.exp ((θ : ℝ) * L.X 1 w) ∂P) ≤ (∫ _ : Ω, (1 : ℝ) ∂P) := by
      apply integral_mono_ae (L.laplace 1 (θ : ℝ) θ.coe_nonneg).1 (integrable_const 1)
      filter_upwards [h] with w hw
      have hmono := hw (zero_le : (0 : Time) ≤ 1)
      change L.X 1 w ≤ L.X 0 w at hmono
      rw [L.X_zero] at hmono
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos θ.coe_nonneg hmono)
    rw [hl] at ht
    exact ((Real.exp_lt_exp.mpr hp).not_ge) (by simpa using ht)
  let τ := Levy.firstStrictNegative X.path
  let H := Kyprianou.Ch03.firstHittingTime L.X (Ioi (x : ℝ))
  let f : Ω → Time := fun w => (show Mass from H w).toNNReal
  have hFin (w : Ω) (hw : H w ≠ ⊤) : H w = (f w : WithTop Time) :=
    (ENNReal.coe_toNNReal hw).symm
  obtain ⟨φ,hφ,hφq,_,h⟩ := Kyprianou.Ch03.upwardFirstPassageLaplaceTransform P F L hnd
    (q : ℝ) q.coe_nonneg
  let r : Time := Real.toNNReal φ
  have hr : (r : ℝ) = φ := Real.coe_toNNReal _ hφ
  have hrq : Mechanism.psi T r = (q : ℝ) := by rwa [← hψ r,hr]
  have hInv := Kyprianou.Ch10.Grey.positive_root_equals_right_inverse T hk q r hq hrq
  have hE : ∀ᵐ w ∂ P, (show Mass from H w) = τ w := by
    have h0 : ∀ᵐ w ∂P, X.path 0 w = (x : ℝ) := by
      rw [ae_iff]
      change P ({w | X.path 0 w = (x : ℝ)}ᶜ) = 0
      rw [measure_compl (measurableSet_eq_fun (X.coordinate_measurable 0) measurable_const)
        (measure_ne_top _ _),show P {w | X.path 0 w = (x : ℝ)} = 1 from X.initial _,measure_univ,tsub_self]
    filter_upwards [h0] with w hw
    unfold H
    have hfun : L.X = (fun t w => X.path 0 w - X.path t w) := by funext t w; exact hZ t w
    rw [hfun]
    exact Kyprianou.Ch10.Bridges.reflected_first_hitting_matches_negative_entry X.path w _ x.coe_nonneg hw
  let g : Ω → ℝ := fun w => if τ w = ⊤ then 0 else Real.exp (-((q : ℝ) * (τ w).toReal))
  have hτ := Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX
  have hgM : Measurable g := Measurable.ite (hτ (measurableSet_singleton ⊤))
    measurable_const (by fun_prop)
  have hgB (w : Ω) : ‖g w‖ ≤ 1 := by
    dsimp [g]
    split
    · simp
    · rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
  have hgI : Integrable g P := (integrable_const (1 : ℝ)).mono' hgM.aestronglyMeasurable
    (Eventually.of_forall hgB)
  have hgN : 0 ≤ᵐ[P] g := Eventually.of_forall fun w => by dsimp [g]; split <;> positivity
  have hGi : (∫ w, g w ∂P) = Real.exp (-φ * (x : ℝ)) := by
    rw [← h _ x.coe_nonneg f (fun w hw => hFin w (by simpa using hw))]
    apply integral_congr_ae
    filter_upwards [hE] with w hw
    change (if τ w = ⊤ then 0 else Real.exp (-((q : ℝ) * (τ w).toReal))) =
      (if (show Mass from H w) = ⊤ then 0 else
        Real.exp (-(q : ℝ) * ((show Mass from H w).toNNReal : ℝ)))
    rw [hw]
    simp only [ENNReal.toReal,neg_mul]
  rw [hInv,ENNReal.toNNReal_coe,expNegMass,if_neg ENNReal.coe_ne_top,ENNReal.coe_toReal,hr]
  change (∫⁻ w, expNegMass q (τ w) ∂P) = _
  have hgF (w : Ω) : expNegMass q (τ w) = ENNReal.ofReal (g w) := by
    by_cases h : τ w = ⊤ <;> simp [expNegMass,g,h]
  simp_rw [hgF]
  rw [← ofReal_integral_eq_lintegral_ofReal hgI hgN,hGi,neg_mul]
