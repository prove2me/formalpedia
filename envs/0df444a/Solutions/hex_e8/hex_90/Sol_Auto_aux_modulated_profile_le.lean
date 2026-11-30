-- Prove2me | solution 1 for Auto.aux_modulated_profile_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:41.015054+00:00
-- url     : https://prove2.me/submissions/416a4bfe-98a7-4938-b0f5-8c0a34444e31

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset
public import Theorems.hex_92.hex_fc.Thm_Auto_aux_scaledIteratedDeriv_fourierPhase_sub_one_le
public import Theorems.hex_c2.hex_d4.Thm_Auto_aux_scaledIteratedDeriv_le_maxUpTo
public import Theorems.hex_4e.hex_20.Thm_Auto_aux_scaledIteratedDeriv_modulated_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (rhoHat : ℝ → ℂ)
    (hrhoHat : ContDiff ℝ N rhoHat) (hrhoHatSupport : HasCompactSupport rhoHat)
    (hsupp : tsupport rhoHat ⊆ Set.Icc (-1) 1) (y : ℝ)
    (hsmall : 2 * Real.pi * |y| ≤ 1) :
    max
        (sSup (Set.range fun xi : ℝ =>
          ‖rhoHat xi * ((Real.fourierChar (xi * y)).1 - 1)‖))
        ((2 * Real.pi)⁻¹ ^ N *
          sSup (Set.range fun xi : ℝ =>
            ‖iteratedDeriv N
              (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) xi‖)) ≤
      (1 + (2 * Real.pi)⁻¹) ^ N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu rhoHat u‖)) N *
        (2 * Real.pi * |y|) := by
  let g : ℝ → ℂ := fun u => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)
  let M : ℝ := aux_maxUpTo
    (fun nu => (2 * Real.pi)⁻¹ ^ nu *
      sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu rhoHat u‖)) N
  let a : ℝ := 2 * Real.pi * |y|
  let q : ℝ := (2 * Real.pi)⁻¹
  let B : ℝ := (1 + q) ^ N * M * a
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqpos : 0 < q := by
    dsimp [q]
    positivity
  have hM : 0 ≤ M := by
    have hzero := aux_scaledIteratedDeriv_le_maxUpTo N 0 rhoHat hrhoHat
      hrhoHatSupport zero_le 0
    have hzero' : ‖rhoHat 0‖ ≤ M := by
      simpa only [pow_zero, one_mul, iteratedDeriv_zero] using hzero
    exact (norm_nonneg (rhoHat 0)).trans hzero'
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hpow : 1 ≤ (1 + q) ^ N :=
    one_le_pow₀ (by linarith)
  have hgsupp : tsupport g ⊆ tsupport rhoHat := by
    change tsupport (rhoHat * fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) ⊆
      tsupport rhoHat
    exact tsupport_mul_subset_left
  have hderivSupp : tsupport (iteratedDeriv N g) ⊆ tsupport rhoHat :=
    (aux_tsupport_iteratedDeriv_subset g N).trans hgsupp
  have hpoint (xi : ℝ) : ‖g xi‖ ≤ B := by
    by_cases hxiMem : xi ∈ tsupport rhoHat
    · have hinterval := hsupp hxiMem
      have hxi : |xi| ≤ 1 := abs_le.2 ⟨by linarith [hinterval.1], hinterval.2⟩
      have hRho := aux_scaledIteratedDeriv_le_maxUpTo N 0 rhoHat hrhoHat
        hrhoHatSupport zero_le xi
      have hPhase := aux_scaledIteratedDeriv_fourierPhase_sub_one_le 0 xi y hxi hsmall
      have hRho' : ‖rhoHat xi‖ ≤ M := by
        simpa only [pow_zero, one_mul, iteratedDeriv_zero] using hRho
      have hPhase' : ‖(Real.fourierChar (xi * y)).1 - 1‖ ≤ a := by
        simpa [iteratedDeriv_zero] using hPhase
      have hmain : ‖rhoHat xi * ((Real.fourierChar (xi * y)).1 - 1)‖ ≤ M * a := by
        rw [norm_mul]
        exact mul_le_mul hRho' hPhase' (norm_nonneg _) hM
      change ‖rhoHat xi * ((Real.fourierChar (xi * y)).1 - 1)‖ ≤ B
      calc
        ‖rhoHat xi * ((Real.fourierChar (xi * y)).1 - 1)‖ ≤ M * a := hmain
        _ = 1 * (M * a) := by ring
        _ ≤ (1 + q) ^ N * (M * a) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg hM ha)
        _ = B := by dsimp [B]; ring
    · have hzero : g xi = 0 := by
        apply Function.notMem_support.mp
        intro hxiSupport
        exact hxiMem (hgsupp (subset_tsupport g hxiSupport))
      rw [hzero]
      simpa using hB
  have hderivPoint (xi : ℝ) : q ^ N * ‖iteratedDeriv N g xi‖ ≤ B := by
    by_cases hxiMem : xi ∈ tsupport rhoHat
    · have hinterval := hsupp hxiMem
      have hxi : |xi| ≤ 1 := abs_le.2 ⟨by linarith [hinterval.1], hinterval.2⟩
      change q ^ N *
          ‖iteratedDeriv N
            (fun u : ℝ => rhoHat u * ((Real.fourierChar (u * y)).1 - 1)) xi‖ ≤ B
      simpa only [q, M, a, B] using
        aux_scaledIteratedDeriv_modulated_le N rhoHat hrhoHat hrhoHatSupport xi y hxi hsmall
    · have hzero : iteratedDeriv N g xi = 0 := by
        apply Function.notMem_support.mp
        intro hxiSupport
        exact hxiMem (hderivSupp (subset_tsupport _ hxiSupport))
      rw [hzero, norm_zero, mul_zero]
      exact hB
  have hsup : sSup (Set.range fun xi : ℝ => ‖g xi‖) ≤ B := by
    apply csSup_le
    · exact ⟨‖g 0‖, ⟨0, rfl⟩⟩
    rintro _ ⟨xi, rfl⟩
    exact hpoint xi
  have hderivSup :
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖) ≤ B / q ^ N := by
    apply csSup_le
    · exact ⟨‖iteratedDeriv N g 0‖, ⟨0, rfl⟩⟩
    rintro _ ⟨xi, rfl⟩
    apply (le_div_iff₀ (pow_pos hqpos _)).2
    calc
      ‖iteratedDeriv N g xi‖ * q ^ N = q ^ N * ‖iteratedDeriv N g xi‖ := by ring
      _ ≤ B := hderivPoint xi
  have hscaledSup : q ^ N *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖) ≤ B := by
    calc
      q ^ N * sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖) ≤
          q ^ N * (B / q ^ N) :=
        mul_le_mul_of_nonneg_left hderivSup (pow_nonneg hq _)
      _ = B := by
        field_simp [ne_of_gt (pow_pos hqpos N)]
  change max (sSup (Set.range fun xi : ℝ => ‖g xi‖))
      (q ^ N * sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖)) ≤ B
  exact max_le hsup hscaledSup
end Auto
