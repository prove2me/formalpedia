-- Prove2me | solution 1 for Auto.swap_weight_bigVphase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:24:07.265885+00:00
-- url     : https://prove2.me/submissions/12944fd2-157e-4697-ba13-a4268c3883b0

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_12.hex_12.Thm_Auto_I_mul_bigVphase_eq
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (W : α → ℂ) (Kf : ℝ → ℂ) (hKf : Continuous Kf)
    (hint : ∀ i j : Fin N, Integrable (fun x ↦ W x * (f i x * conj (f j x))) μ) :
    (∫ x, W x * (∫ θ in (0:ℝ)..1, Kf θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))) ∂μ)
      = ∫ θ in (0:ℝ)..1, Kf θ * ∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ := by
  set sg : Fin N → Fin N → ℂ := fun i j ↦ ((((i : ℤ) - (j : ℤ)).sign : ℝ) : ℂ) with hsg
  set κ : Fin N → Fin N → ℂ :=
    fun i j ↦ ∫ θ in (0:ℝ)..1, Kf θ * eZ ((i : ℤ) - (j : ℤ)) θ with hκ
  have hcont : ∀ i j : Fin N, Continuous fun θ : ℝ ↦ Kf θ * eZ ((i : ℤ) - (j : ℤ)) θ :=
    fun i j ↦ hKf.mul (continuous_eZ _)
  -- the pointwise inner integral
  have hinner : ∀ x : α,
      W x * (∫ θ in (0:ℝ)..1, Kf θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)))
      = ∑ i : Fin N, ∑ j : Fin N, (-(sg i j) * κ i j) * (W x * (f i x * conj (f j x))) := by
    intro x
    have hexp : ∀ θ : ℝ, Kf θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))
        = ∑ i : Fin N, ∑ j : Fin N,
            (-(sg i j) * (f i x * conj (f j x))) * (Kf θ * eZ ((i : ℤ) - (j : ℤ)) θ) := by
      intro θ
      rw [I_mul_bigVphase_eq, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsg]; ring
    rw [intervalIntegral.integral_congr (fun θ _ ↦ hexp θ),
      intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
        (f := fun (i : Fin N) (θ : ℝ) ↦ ∑ j : Fin N,
          (-(sg i j) * (f i x * conj (f j x))) * (Kf θ * eZ ((i : ℤ) - (j : ℤ)) θ))
        (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
          (hcont i j).const_mul _).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (j : Fin N) (θ : ℝ) ↦
        (-(sg i j) * (f i x * conj (f j x))) * (Kf θ * eZ ((i : ℤ) - (j : ℤ)) θ))
      (fun j _ ↦ ((hcont i j).const_mul _).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [hκ]
    ring
  -- the pointwise outer integrand
  have houter : ∀ θ : ℝ, (∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N,
          (-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) *
            ∫ x, W x * (f i x * conj (f j x)) ∂μ := by
    intro θ
    have hx : ∀ x : α, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))
        = ∑ i : Fin N, ∑ j : Fin N,
            (-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) * (W x * (f i x * conj (f j x))) := by
      intro x
      rw [I_mul_bigVphase_eq, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsg]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hx),
      integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ (hint i j).const_mul _)]
    exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _)]
  rw [intervalIntegral.integral_congr (fun θ _ ↦ by rw [houter θ])]
  have hKcont : ∀ i j : Fin N, Continuous fun θ : ℝ ↦ Kf θ *
      ((-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) * ∫ x, W x * (f i x * conj (f j x)) ∂μ) :=
    fun i j ↦ hKf.mul (((continuous_const.mul (continuous_eZ _)).mul continuous_const))
  have hKsum : ∀ θ : ℝ, Kf θ * ∑ i : Fin N, ∑ j : Fin N,
      (-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) * ∫ x, W x * (f i x * conj (f j x)) ∂μ
      = ∑ i : Fin N, ∑ j : Fin N, Kf θ *
          ((-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) *
            ∫ x, W x * (f i x * conj (f j x)) ∂μ) := by
    intro θ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hKsum θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (i : Fin N) (θ : ℝ) ↦ ∑ j : Fin N, Kf θ *
        ((-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) * ∫ x, W x * (f i x * conj (f j x)) ∂μ))
      (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ hKcont i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ (hint i j).const_mul _),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (j : Fin N) (θ : ℝ) ↦ Kf θ *
        ((-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) * ∫ x, W x * (f i x * conj (f j x)) ∂μ))
      (fun j _ ↦ (hKcont i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  have hpull : ∀ θ : ℝ, Kf θ *
      ((-(sg i j) * eZ ((i : ℤ) - (j : ℤ)) θ) * ∫ x, W x * (f i x * conj (f j x)) ∂μ)
      = (-(sg i j) * ∫ x, W x * (f i x * conj (f j x)) ∂μ) *
          (Kf θ * eZ ((i : ℤ) - (j : ℤ)) θ) := fun θ ↦ by ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hpull θ),
    intervalIntegral.integral_const_mul]
  simp only [hκ]
  ring
end Auto
