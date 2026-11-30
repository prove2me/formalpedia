-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_finite_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:53:50.235673+00:00
-- url     : https://prove2.me/submissions/dd37f1d1-54d0-4c54-b4af-d51061ca2c0c

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_13.hex_24.Thm_Auto_aux_reductionGaussianExpansion_weight_summable
public import Theorems.hex_c2.hex_4f.Thm_Auto_aux_reductionGaussianExpansion_term_measurable
public import Theorems.hex_a5.hex_ce.Thm_Auto_aux_reductionGaussianExpansion_term_integrable
public import Theorems.hex_bc.hex_bd.Thm_Auto_aux_reductionGaussianExpansion_finite_summable
public import Theorems.hex_ef.hex_da.Thm_Auto_aux_integrable_tsum_of_nonneg
public import Theorems.hex_77.hex_e9.Thm_Auto_aux_integral_twoDimensionalGaussian
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_82.hex_dc.Thm_Auto_aux_twoDimensionalGaussian_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {α : Type*} (B : Finset α) (p : α → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : α → Fin 2) (j : ℤ) :
    Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
      ∑ b ∈ B, twoDimensionalGaussian
          (fun r => gaussianExpansionPair (p b) m r j) (u b) v) := by
  classical
  let F : (Fin 2 → ℕ) → RealPlane → ℝ := fun m v =>
    ∑ b ∈ B, gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair (p b) m r j) (u b) v
  have hmeas (m : Fin 2 → ℕ) : Measurable (F m) := by
    apply Finset.measurable_sum
    intro b hb
    exact aux_reductionGaussianExpansion_term_measurable (p b) (hp b hb) (u b) j m
  have hnonneg (m : Fin 2 → ℕ) (v : RealPlane) : 0 ≤ F m v := by
    apply Finset.sum_nonneg
    intro b hb
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    apply aux_twoDimensionalGaussian_nonneg
    intro r
    simp only [gaussianExpansionPair]
    exact mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos (hp b hb r) j)
  have hsum (v : RealPlane) : Summable (fun m : Fin 2 → ℕ => F m v) := by
    simpa [F, Finset.mul_sum] using
      aux_reductionGaussianExpansion_finite_summable B p hp u j v
  have hint (m : Fin 2 → ℕ) : Integrable (F m) := by
    dsimp [F]
    apply integrable_finsetSum
    intro b hb
    exact aux_reductionGaussianExpansion_term_integrable (p b) (hp b hb) (u b) j m
  have hFint (m : Fin 2 → ℕ) :
      (∫ v : RealPlane, F m v) = (B.card : ℝ) * gaussianExpansionWeight m := by
    dsimp [F]
    rw [integral_finsetSum]
    · calc
        ∑ b ∈ B, ∫ v : RealPlane, gaussianExpansionWeight m *
            twoDimensionalGaussian (fun r => gaussianExpansionPair (p b) m r j) (u b) v =
            ∑ b ∈ B, gaussianExpansionWeight m := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [integral_const_mul]
              rw [aux_integral_twoDimensionalGaussian]
              · ring
              · intro r
                simp only [gaussianExpansionPair]
                exact mul_pos (pow_pos (by norm_num) _)
                  (aux_spacedSequence_pos (hp b hb r) j)
        _ = (B.card : ℝ) * gaussianExpansionWeight m := by
          simp [nsmul_eq_mul]
    · intro b hb
      exact aux_reductionGaussianExpansion_term_integrable (p b) (hp b hb) (u b) j m
  have hintsum : Summable (fun m : Fin 2 → ℕ => ∫ v : RealPlane, F m v) := by
    refine (aux_reductionGaussianExpansion_weight_summable.mul_left (B.card : ℝ)).congr ?_
    intro m
    exact (hFint m).symm
  have hmain := aux_integrable_tsum_of_nonneg F hmeas hnonneg hsum hint hintsum
  have hfun :
      (fun v : RealPlane => ∑' m : Fin 2 → ℕ, F m v) =
        (fun v : RealPlane => ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (p b) m r j) (u b) v) := by
    funext v
    apply tsum_congr
    intro m
    dsimp [F]
    rw [Finset.mul_sum]
  rw [← hfun]
  exact hmain
end Auto
