-- Prove2me | solution 1 for Auto.aux_finite_dyadic_gaussian_series_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:54.954706+00:00
-- url     : https://prove2.me/submissions/be02e13b-c19e-45dc-b565-bbcf48bf12f8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_ce.hex_4c.Thm_Auto_aux_finite_dyadic_gaussian_series_summable
public import Theorems.hex_e5.hex_8a.Thm_Auto_aux_gaussianDominationWeight_summable
public import Theorems.hex_6a.hex_c0.Thm_Auto_aux_dyadic_gaussian_term_measurable
public import Theorems.hex_3a.hex_9d.Thm_Auto_aux_dyadic_gaussian_term_integrable
public import Theorems.hex_5c.hex_14.Thm_Auto_aux_integral_dyadic_gaussian_term
public import Theorems.hex_ef.hex_da.Thm_Auto_aux_integrable_tsum_of_nonneg
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_82.hex_dc.Thm_Auto_aux_twoDimensionalGaussian_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (j : ℤ) :
    Integrable (fun v : RealPlane =>
      ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v) := by
  classical
  let F : (Fin 2 → ℕ) → RealPlane → ℝ := fun m v =>
    ∑ b ∈ B, aux_gaussianDominationWeight m *
      aux_dominatingGaussianTerm
        (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v
  have hmeas (m : Fin 2 → ℕ) : Measurable (F m) := by
    apply Finset.measurable_sum
    intro b hb
    exact aux_dyadic_gaussian_term_measurable (p b) (hp b hb) (u b) j m
  have hnonneg (m : Fin 2 → ℕ) (v : RealPlane) : 0 ≤ F m v := by
    apply Finset.sum_nonneg
    intro b hb
    apply mul_nonneg (aux_gaussianDominationWeight_nonneg m)
    apply aux_twoDimensionalGaussian_nonneg
    intro r
    exact mul_pos (pow_pos (by norm_num) _)
      (aux_spacedSequence_pos (hp b hb r) j)
  have hsum (v : RealPlane) : Summable (fun m : Fin 2 → ℕ => F m v) := by
    simpa [F, Finset.mul_sum] using
      aux_finite_dyadic_gaussian_series_summable B p hp u j v
  have hint (m : Fin 2 → ℕ) : Integrable (F m) := by
    dsimp [F]
    apply integrable_finsetSum
    intro b hb
    exact aux_dyadic_gaussian_term_integrable (p b) (hp b hb) (u b) j m
  have hFint (m : Fin 2 → ℕ) :
      (∫ v : RealPlane, F m v) = (B.card : ℝ) * aux_gaussianDominationWeight m := by
    dsimp [F]
    rw [integral_finsetSum]
    · calc
        ∑ b ∈ B, ∫ v : RealPlane,
            aux_gaussianDominationWeight m *
              aux_dominatingGaussianTerm
                (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v =
            ∑ b ∈ B, aux_gaussianDominationWeight m := by
              apply Finset.sum_congr rfl
              intro b hb
              exact aux_integral_dyadic_gaussian_term (p b) (hp b hb) (u b) j m
        _ = (B.card : ℝ) * aux_gaussianDominationWeight m := by
          simp [nsmul_eq_mul]
    · intro b hb
      exact aux_dyadic_gaussian_term_integrable (p b) (hp b hb) (u b) j m
  have hintsum : Summable (fun m : Fin 2 → ℕ => ∫ v : RealPlane, F m v) := by
    refine (aux_gaussianDominationWeight_summable.mul_left (B.card : ℝ)).congr ?_
    intro m
    exact (hFint m).symm
  have hmain := aux_integrable_tsum_of_nonneg F hmeas hnonneg hsum hint hintsum
  have hfun :
      (fun v : RealPlane => ∑' m : Fin 2 → ℕ, F m v) =
        (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
          aux_gaussianDominationWeight m *
            ∑ b ∈ B, aux_dominatingGaussianTerm
              (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v) := by
    funext v
    apply tsum_congr
    intro m
    dsimp [F]
    rw [Finset.mul_sum]
  rw [← hfun]
  exact hmain
end Auto
