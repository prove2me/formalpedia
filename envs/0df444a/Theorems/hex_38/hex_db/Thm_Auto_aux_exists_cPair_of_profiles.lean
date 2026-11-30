-- Prove2me | Theorems.hex_38.hex_db.Thm_Auto_aux_exists_cPair_of_profiles
-- name    : Auto.aux_exists_cPair_of_profiles
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:21.256129+00:00
-- url     : https://prove2.me/theorems/38db59c8-cf2a-46bd-b32b-7ce1583ceac9
-- title:
--   Auto: aux exists c Pair of profiles
-- statement:
--   For `existsUniversalPair`, package two suitable frequency profiles into a `(c,N)`-pair.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L217-L278
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L217-L278

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_exists_cPair_of_profiles
    (c : ℝ) (N : ℕ) (A B : ℝ → ℂ) (hc : 0 < c)
    (hAcompact : HasCompactSupport A) (hAsmooth : ContDiff ℝ (⊤ : ℕ∞) A)
    (hAreal : ∀ xi : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ A xi = r)
    (hAeven : ∀ xi : ℝ, A (-xi) = A xi)
    (hAsupport : Function.support A ⊆ Set.Icc (-1 : ℝ) 1)
    (hAone : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), A xi = 1)
    (hAderiv : ∀ xi ∈ Set.Icc (-1 : ℝ) 1, ∀ m : ℕ, m ≤ N →
      ‖iteratedDeriv m A xi‖ ≤ c)
    (hBcompact : HasCompactSupport B) (hBsmooth : ContDiff ℝ (⊤ : ℕ∞) B)
    (hBreal : ∀ xi : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ B xi = r)
    (hBeven : ∀ xi : ℝ, B (-xi) = B xi)
    (hBsupport : Function.support B ⊆ Set.Icc (-1 : ℝ) 1)
    (hBone : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), B xi = 1)
    (hBderiv : ∀ xi ∈ Set.Icc (-1 : ℝ) 1, ∀ m : ℕ, m ≤ N →
      ‖iteratedDeriv m B xi‖ ≤ c)
    (hpartition : ∀ xi : ℝ, A xi ^ 2 + (1 - B xi) ^ 2 = 1) :
    ∃ phi0 phi1 : SchwartzMap ℝ ℝ, cPair c N phi0 phi1 := by sorry
