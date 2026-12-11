-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity_v2_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:56:48.897774+00:00
-- url     : https://prove2.me/submissions/9d8757e2-cfbb-49e9-9100-c31acdcdbb23

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity_v2_clean2
-- Original card          : Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity_v2_clean
-- Original proof         : submission a0585e4b-1915-482a-995d-41cf90a1fa8e by pageman (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of pageman.
--

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_63.hex_66.Thm_Kyprianou_Ch10_Draft_guard_mechanism_psi_at_zero
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_levy_occupation_density_clean3
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)
-- CARD-PREAMBLE-END

namespace Kyprianou.Ch10.Round18
/-- No killing means the mechanism vanishes at the origin. -/
lemma psi_zero_of_no_killing (T : Mechanism.Parameters) (hk : T.killing = 0) :
    Mechanism.psi T 0 = 0 := by
  have h := (Kyprianou.Ch10.Draft.guard_mechanism_psi_at_zero T).1
  rw [h]
  have hcast : (T.killing : ℝ) = 0 := by exact_mod_cast hk
  rw [hcast]
  norm_num

/-- The secant slope of the mechanism from the origin is nondecreasing. -/
lemma secant_slope_monotone (T : Mechanism.Parameters)
    (hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)))
    (hzero : Mechanism.psi T 0 = 0) {a b : Time} (ha : 0 < a) (hab : a ≤ b) :
    Mechanism.psi T a / (a : ℝ) ≤ Mechanism.psi T b / (b : ℝ) := by
  have hcast (t : Time) : Real.toNNReal (t : ℝ) = t := by
    apply NNReal.coe_injective
    simpa using Real.coe_toNNReal (t : ℝ) (NNReal.coe_nonneg t)
  have hcast0 : Real.toNNReal (0 : ℝ) = 0 := by
    apply NNReal.coe_injective
    simpa using Real.coe_toNNReal (0 : ℝ) (by norm_num)
  have hmem0 : (0 : ℝ) ∈ Ici 0 := by simp
  have hmemA : (a : ℝ) ∈ Ici 0 := by simpa using (NNReal.coe_nonneg a)
  have hmemB : (b : ℝ) ∈ Ici 0 := by simpa using (NNReal.coe_nonneg b)
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact lt_of_lt_of_le haR this
  have hsec := hconv.secant_mono (a := (0 : ℝ)) (x := (a : ℝ)) (y := (b : ℝ))
    hmem0 hmemA hmemB (ne_of_gt haR) (ne_of_gt hbR) hab
  rw [hcast a, hcast b, hcast0] at hsec
  rw [hzero] at hsec
  simpa using hsec

/-- Convexity, a vanishing origin and one positive value force the mechanism to
tend to plus infinity. -/
lemma mechanism_grows_of_convex (T : Mechanism.Parameters)
    (hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)))
    (hzero : Mechanism.psi T 0 = 0) {θ₀ : Time} (hθ₀ : 0 < θ₀)
    (hpos : 0 < Mechanism.psi T θ₀) :
    MechanismGrows T := by
  have hθ₀R : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast hθ₀
  have hgrow : ∀ θ : Time, θ₀ ≤ θ →
      (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * (θ : ℝ) ≤ Mechanism.psi T θ := by
    intro θ hθ
    have hdiv := secant_slope_monotone T hconv hzero hθ₀ hθ
    have hθR : (0 : ℝ) < (θ : ℝ) := by
      have : (θ₀ : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ
      exact lt_of_lt_of_le hθ₀R this
    have hmul := (le_div_iff₀ hθR).mp hdiv
    simpa using hmul
  have hslope : 0 ≤ Mechanism.psi T θ₀ / (θ₀ : ℝ) := le_of_lt (div_pos hpos hθ₀R)
  unfold MechanismGrows
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let m : ℝ := max 1 (b / Mechanism.psi T θ₀)
  have hm1 : (1 : ℝ) ≤ m := le_max_left _ _
  have hmb : b / Mechanism.psi T θ₀ ≤ m := le_max_right _ _
  have hmpos : (0 : ℝ) ≤ m := by
    have h1 : (1 : ℝ) ≤ m := hm1
    linarith
  refine ⟨Real.toNNReal ((θ₀ : ℝ) * m), ?_⟩
  intro a ha
  have hvnonneg : 0 ≤ (θ₀ : ℝ) * m := mul_nonneg (le_of_lt hθ₀R) hmpos
  have ha' : (θ₀ : ℝ) * m ≤ (a : ℝ) := by
    have hle : (Real.toNNReal ((θ₀ : ℝ) * m) : ℝ) ≤ (a : ℝ) := NNReal.coe_le_coe.mpr ha
    rwa [Real.coe_toNNReal _ hvnonneg] at hle
  have hθ₀a : θ₀ ≤ a := by
    have h1 : (θ₀ : ℝ) ≤ (θ₀ : ℝ) * m := by
      calc (θ₀ : ℝ) = (θ₀ : ℝ) * 1 := by ring
        _ ≤ (θ₀ : ℝ) * m := mul_le_mul_of_nonneg_left hm1 (le_of_lt hθ₀R)
    have h2 : (θ₀ : ℝ) ≤ (a : ℝ) := le_trans h1 ha'
    exact_mod_cast h2
  have hstep := hgrow a hθ₀a
  have hmul1 : (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * ((θ₀ : ℝ) * m)
      ≤ (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * (a : ℝ) :=
    mul_le_mul_of_nonneg_left ha' hslope
  have hmul2 : Mechanism.psi T θ₀ * m
      ≤ (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * ((θ₀ : ℝ) * m) := by
    have hcore : (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * ((θ₀ : ℝ) * m)
        = (Mechanism.psi T θ₀ / (θ₀ : ℝ) * (θ₀ : ℝ)) * m := by ring
    rw [hcore]
    have hle : Mechanism.psi T θ₀ ≤ Mechanism.psi T θ₀ / (θ₀ : ℝ) * (θ₀ : ℝ) :=
      (div_le_iff₀ hθ₀R).mp (le_refl (Mechanism.psi T θ₀ / (θ₀ : ℝ)))
    exact mul_le_mul_of_nonneg_right hle hmpos
  have hfinal : b ≤ Mechanism.psi T θ₀ * m := by
    have : b ≤ m * Mechanism.psi T θ₀ := (div_le_iff₀ hpos).mp hmb
    simpa [mul_comm] using this
  have hkey : b ≤ (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * (a : ℝ) := by
    exact le_trans hfinal (le_trans hmul2 hmul1)
  exact le_trans hkey hstep

end Kyprianou.Ch10.Round18

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) →
      (∀ x : Time, 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        IsZeroScaleFunction T W →
        Continuous W →
        (∀ a : Time, 0 < a → 0 < W a) →
        ∀ B : Set ℝ, MeasurableSet B →
          (∫⁻ t in Set.Ici (0 : ℝ),
            C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
              (volume : Measure ℝ)) =
          (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
            ENNReal.ofReal ((y / (x : ℝ)) *
              (W (Real.toNNReal y) -
                (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
              (volume : Measure ℝ))) := by
  intro Ω m X T hX hL hk hslope hpos x hx C W hC hW hc hWp B hB
  have hzero : Mechanism.psi T 0 = 0 :=
    Kyprianou.Ch10.Round18.psi_zero_of_no_killing T hk
  have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)) :=
    (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hg : MechanismGrows T := by
    refine Kyprianou.Ch10.Round18.mechanism_grows_of_convex T hconv hzero (θ₀ := 1) ?_ ?_
    · norm_num
    · exact hpos 1 (by norm_num)
  exact Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean3
    X T hX hL hk hslope hg x hx C W hC hW hc hWp B hB
