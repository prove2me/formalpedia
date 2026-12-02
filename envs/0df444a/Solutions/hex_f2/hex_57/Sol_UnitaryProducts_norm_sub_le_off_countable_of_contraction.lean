-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_off_countable_of_contraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:06.856981+00:00
-- url     : https://prove2.me/submissions/2b0e7b6b-97fc-47f1-bc98-301909076f7a

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_89.hex_69.Thm_UnitaryProducts_norm_le_add_of_abs_re_inner_deriv_le_off_countable
public import Theorems.hex_de.hex_a6.Thm_UnitaryProducts_evalCLM_apply
public import Theorems.hex_8f.hex_f6.Thm_UnitaryProducts_norm_evalCLM_apply_le
public import Theorems.hex_5f.hex_17.Thm_UnitaryProducts_re_inner_I_smul_hermitian_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {K K' U U' : ℝ → 𝕄} {a b η : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hK' : ∀ t ∈ Icc a b, t ∉ S → (K' t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hU'c : ContinuousOn U' (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (K t * U t)) (Icc a b) t)
    (hU' : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U' (-I • (K' t * U' t)) (Icc a b) t)
    (hUnit : ∀ t ∈ Icc a b, ‖U t‖ ≤ 1)
    (hη : ∀ t ∈ Icc a b, t ∉ S → ‖K t - K' t‖ ≤ η) :
    ‖U b - U' b‖ ≤ ‖U a - U' a‖ + η * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  obtain ⟨t₀, hn₀, ht₀⟩ := (hS.dense_compl ℝ).exists_between hab
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη t₀ (Ioo_subset_Icc_self ht₀) hn₀)
  -- Step 1: Y = U - U' solves Y' = -iK'Y + F with ‖F‖ = ‖(K - K')U‖ ≤ η off S.
  set Y : ℝ → 𝕄 := fun t ↦ U t - U' t with hYdef
  set F : ℝ → 𝕄 := fun t ↦ -I • ((K t - K' t) * U t) with hFdef
  have hYd : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt Y (-I • (K' t * Y t) + F t) (Icc a b) t :=
    fun t ht hn ↦ by
    refine ((hU t ht hn).sub (hU' t ht hn)).congr_deriv ?_
    change -I • (K t * U t) - -I • (K' t * U' t)
      = -I • (K' t * (U t - U' t)) + -I • ((K t - K' t) * U t)
    rw [mul_sub, sub_mul, smul_sub, smul_sub]
    abel
  have hFnorm : ∀ t ∈ Icc a b, t ∉ S → ‖F t‖ ≤ η := fun t ht hn ↦ by
    simp only [hFdef, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_mul_le_of_le (hη t ht hn) (hUnit t ht)).trans_eq (mul_one η)
  -- Step 2: for each vector v, the radial part of -iK'Yv vanishes because K' is Hermitian, so
  -- ‖Y(b)v‖ ≤ ‖Y(a)v‖ + η‖v‖(b - a); taking the supremum over v bounds the operator norm.
  have hvec : ∀ v : EuclideanSpace ℂ (Fin d),
      ‖evalCLM v (Y b)‖ ≤ (‖Y a‖ + η * (b - a)) * ‖v‖ := by
    intro v
    have hyd : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt (fun s ↦ evalCLM v (Y s))
        (evalCLM v (-I • (K' t * Y t) + F t)) (Icc a b) t := fun t ht hn ↦
      ((evalCLM v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hYd t ht hn)
    have hre : ∀ t ∈ Icc a b, t ∉ S →
        |(inner ℂ (evalCLM v (Y t)) (evalCLM v (-I • (K' t * Y t) + F t)) : ℂ).re|
          ≤ (η * ‖v‖) * ‖evalCLM v (Y t)‖ := by
      intro t ht hn
      have hsplit : evalCLM v (-I • (K' t * Y t) + F t)
          = (-I : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) (K' t) (evalCLM v (Y t)))
            + evalCLM v (F t) := by
        rw [map_add, map_smul]; congr 2; simp [evalCLM_apply]
      rw [hsplit, inner_add_right, Complex.add_re,
        re_inner_I_smul_hermitian_eq_zero (hK' t ht hn), zero_add]
      calc |(inner ℂ (evalCLM v (Y t)) (evalCLM v (F t)) : ℂ).re|
          ≤ ‖(inner ℂ (evalCLM v (Y t)) (evalCLM v (F t)) : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖evalCLM v (Y t)‖ * ‖evalCLM v (F t)‖ := norm_inner_le_norm _ _
        _ ≤ ‖evalCLM v (Y t)‖ * (η * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((norm_evalCLM_apply_le v (F t)).trans
              (mul_le_mul_of_nonneg_right (hFnorm t ht hn) (norm_nonneg v))) (norm_nonneg _)
        _ = (η * ‖v‖) * ‖evalCLM v (Y t)‖ := by ring
    have hmain := norm_le_add_of_abs_re_inner_deriv_le_off_countable S hS hab.le
      (mul_nonneg hη0 (norm_nonneg v))
      ((evalCLM v).continuous.comp_continuousOn (hUc.sub hU'c))
      (fun t ht hn ↦ hyd t (Ioo_subset_Icc_self ht) hn)
      (fun t ht hn ↦ hre t (Ioo_subset_Icc_self ht) hn)
    calc ‖evalCLM v (Y b)‖ ≤ ‖evalCLM v (Y a)‖ + (η * ‖v‖) * (b - a) := hmain
      _ ≤ ‖Y a‖ * ‖v‖ + (η * ‖v‖) * (b - a) := add_le_add (norm_evalCLM_apply_le v (Y a)) le_rfl
      _ = (‖Y a‖ + η * (b - a)) * ‖v‖ := by ring
  rw [← Matrix.l2_opNorm_toEuclideanCLM (Y b)]
  exact ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (mul_nonneg hη0 (by linarith))) hvec
end UnitaryProducts
