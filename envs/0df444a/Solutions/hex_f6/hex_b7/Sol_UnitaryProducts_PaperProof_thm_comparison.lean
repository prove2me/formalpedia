-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:58.394273+00:00
-- url     : https://prove2.me/submissions/869e670f-6f55-436a-ad9d-07c510e1faa8

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Theorems.hex_d1.hex_ce.Thm_UnitaryProducts_Paper_comparison_with_jumps
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ}
    (m : ℕ) (p : ℕ → ℝ) (hp : Monotone p) (ha : p 0 = a) (hb : p (m + 1) = b)
    (K G U V R : ℝ → 𝕄) (Y : ℕ → ℝ → 𝕄) (S : Set ℝ) (hS : S.Countable)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hYreg : ∀ j ≤ m, ∃ Yd : ℝ → 𝕄, IsRegulated Yd (p j) (p (j + 1)) ∧
      ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S → HasDerivAt (Y j) (Yd t) t)
    (hYc : ∀ j ≤ m, ContinuousOn (Y j) (Icc (p j) (p (j + 1))))
    (hYd : ∀ j ≤ m, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S →
      HasDerivAt (Y j) (K t - G t - I • (K t * Y j t - Y j t * G t) - R t) t) :
    star (U b) * V b - 1 = (∫ t in a..b, I • (star (U t) * R t * V t)) +
      I • (star (U b) * Y m b * V b) - I • Y 0 a -
      I • ∑ j ∈ Finset.range m,
        star (U (p (j + 1))) * (Y (j + 1) (p (j + 1)) - Y j (p (j + 1))) *
          V (p (j + 1)) := by
  have hab : a ≤ b := ha ▸ hb ▸ hp (Nat.zero_le (m + 1))
  have hpiece (j : ℕ) (hj : j ≤ m) : uIcc (p j) (p (j + 1)) ⊆ uIcc a b := by
    rw [uIcc_of_le (hp (Nat.le_succ j)), uIcc_of_le hab]
    exact Icc_subset_Icc (ha ▸ hp (Nat.zero_le j))
      (hb ▸ hp (Nat.add_le_add_right hj 1))
  -- On each piece the residual equals an integrable regulated expression almost everywhere.
  have hRi_piece (j : ℕ) (hj : j ≤ m) :
      IntervalIntegrable R volume (p j) (p (j + 1)) := by
    obtain ⟨Yd, hYdr, hYdd⟩ := hYreg j hj
    have hle : p j ≤ p (j + 1) := hp (Nat.le_succ j)
    have hKi := (hKr.intervalIntegrable_on hab).mono_set (hpiece j hj)
    have hGi := (hGr.intervalIntegrable_on hab).mono_set (hpiece j hj)
    have hYu : ContinuousOn (Y j) (uIcc (p j) (p (j + 1))) := by
      simpa only [uIcc_of_le hle] using hYc j hj
    have hcandidate := ((hKi.sub hGi).sub (hYdr.intervalIntegrable_on hle)).sub
      (((hKi.mul_continuousOn hYu).sub (hGi.continuousOn_mul hYu)).smul I)
    apply hcandidate.congr_ae
    rw [uIoc_of_le hle, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ∀ᵐ t ∂volume.restrict (Ioo (p j) (p (j + 1))),
      K t - G t - Yd t - I • (K t * Y j t - Y j t * G t) = R t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hS.ae_notMem volume] with t ht hti
    have hderiv := (hYdd t hti ht).unique (hYd j hj t hti ht)
    rw [hderiv]
    abel
  -- Adjacent integrable pieces cover the interval, including repeated partition points.
  have hRi_prefix : ∀ k ≤ m + 1, IntervalIntegrable R volume (p 0) (p k) := by
    intro k
    induction k with
    | zero => intro _; exact IntervalIntegrable.refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hRi_piece k (by omega))
  have hRi : IntervalIntegrable R volume a b := by
    simpa only [ha, hb] using hRi_prefix (m + 1) le_rfl
  have hpiecewise := comparison_with_jumps m p hp ha hb K G U V R Y S hS
    hU hV hRi hYc hYd
  -- Distribute I over the endpoint difference and regroup the right side.
  simpa only [smul_sub, add_sub_assoc] using hpiecewise
end UnitaryProducts.PaperProof
