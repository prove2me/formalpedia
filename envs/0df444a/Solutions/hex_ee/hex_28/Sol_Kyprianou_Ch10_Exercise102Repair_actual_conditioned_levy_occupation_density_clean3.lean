-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:55:46.093292+00:00
-- url     : https://prove2.me/submissions/a93f7cc1-8b1a-4029-aa30-32ee1d796cd1

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean2
-- Original card          : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean
-- Original proof         : submission 5045acb2-9363-454a-8f15-43d4ac138f6b by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_17.hex_eb.Thm_Kyprianou_Ch10_Exercise102Repair_actual_upper_killed_occupation_clean3
import Theorems.hex_41.hex_0d.Thm_Kyprianou_Ch10_Exercise102Repair_levy_conditioned_measure_sigma_finite
import Theorems.hex_b5.hex_fb.Thm_Kyprianou_Ch10_Exercise102Repair_levy_conditioned_occupation_from_killed_density
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : MechanismGrows T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (W : Time → ℝ) (hC : IsLevyConditioning X x C) (hW : IsZeroScaleFunction T W)
    (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ B}) =
      ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / (x : ℝ)) *
        (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ)))))) := by
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hX.1
  letI : SigmaFinite C.tilted :=
    Kyprianou.Ch10.Exercise102Repair.levy_conditioned_measure_sigma_finite X x hx C hC
  let d : ℝ → ℝ := fun y => W (Real.toNNReal y) -
      (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ))))
  have hd : Measurable d := (hc.measurable.comp continuous_real_toNNReal.measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const (hc.measurable.comp
      (continuous_real_toNNReal.measurable.comp (measurable_id.sub_const (x : ℝ)))))
  exact Kyprianou.Ch10.Exercise102Repair.levy_conditioned_occupation_from_killed_density
    X hX hJ x hx C hC d hd
    (fun A hA => Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean3
      X T hX hJ hL hk hg hs x hx W hW hc hWp A hA) B hB
