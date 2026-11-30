-- Prove2me | solution 1 for mass_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:00.589821+00:00
-- url     : https://prove2.me/submissions/d1fc8ddc-5945-470b-969b-a9c7b31895d0

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ff.hex_53.Thm_greenPotD_sub
public import Theorems.hex_18.hex_20.Thm_cs_bound
public import Theorems.hex_4f.hex_69.Thm_integral_sq_weight_greenPotD_le
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {b : ℂ → ℝ} {B : ℝ} (hb : Measurable b) (hB : ∀ η ∈ ball (0 : ℂ) 1, |b η| ≤ B)
    {F F' q q' : ℂ → ℝ} (hF : MemLp F 2 (volume.restrict (ball (0 : ℂ) 1))) (hF' : MemLp F' 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hq' : MemLp q' 2 (volume.restrict (ball (0 : ℂ) 1))) (hFm : StronglyMeasurable F)
    (hF'm : StronglyMeasurable F') (hqm : StronglyMeasurable q) (hq'm : StronglyMeasurable q')
    {A0 Bq δ : ℝ} (hA0 : 0 ≤ A0) (hBq : 0 ≤ Bq) (hδ : 0 ≤ δ)
    (hFb : ∫ x in ball (0 : ℂ) 1, F x ^ 2 ≤ A0 ^ 2) (hqb : ∫ x in ball (0 : ℂ) 1, q' x ^ 2 ≤ Bq ^ 2)
    (hd : ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 ≤ δ ^ 2)
    (hd' : ∫ x in ball (0 : ℂ) 1, (q' x - F' x) ^ 2 ≤ δ ^ 2) :
    |(∫ x in ball (0 : ℂ) 1, (b x * greenPotD q x) * (b x * greenPotD q' x)) -
      ∫ x in ball (0 : ℂ) 1, (b x * greenPotD F x) * (b x * greenPotD F' x)| ≤
      (B * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const) ^ 2 * (Bq + A0) * δ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_ball_self one_pos))
  set κ := B * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨h1, h1b⟩ := integral_sq_weight_greenPotD_le (r := fun y => q y - F y) hb hB (hq.sub hF) (hqm.sub hFm)
  obtain ⟨h2, h2b⟩ := integral_sq_weight_greenPotD_le hb hB hq' hq'm
  obtain ⟨h3, h3b⟩ := integral_sq_weight_greenPotD_le hb hB hF hFm
  obtain ⟨h4, h4b⟩ := integral_sq_weight_greenPotD_le (r := fun y => q' y - F' y) hb hB (hq'.sub hF') (hq'm.sub hF'm)
  obtain ⟨h5, -⟩ := integral_sq_weight_greenPotD_le hb hB hq hqm
  obtain ⟨h6, -⟩ := integral_sq_weight_greenPotD_le hb hB hF' hF'm
  have e : (∫ x in ball (0 : ℂ) 1, (b x * greenPotD q x) * (b x * greenPotD q' x)) -
      ∫ x in ball (0 : ℂ) 1, (b x * greenPotD F x) * (b x * greenPotD F' x) =
      (∫ x in ball (0 : ℂ) 1, (b x * greenPotD (fun y => q y - F y) x) *
        (b x * greenPotD q' x)) +
      ∫ x in ball (0 : ℂ) 1, (b x * greenPotD F x) * (b x * greenPotD (fun y => q' y - F' y) x) := by
    rw [← integral_add (f := fun x => (b x * greenPotD (fun y => q y - F y) x) *
          (b x * greenPotD q' x))
        (g := fun x => (b x * greenPotD F x) * (b x * greenPotD (fun y => q' y - F' y) x))
        (h1.integrable_mul h2) (h3.integrable_mul h4),
      ← integral_sub (f := fun x => (b x * greenPotD q x) * (b x * greenPotD q' x))
        (g := fun x => (b x * greenPotD F x) * (b x * greenPotD F' x))
        (h5.integrable_mul h2) (h3.integrable_mul h6)]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [greenPotD_sub hq hF (mem_ball_zero_iff.1 hx).le,
      greenPotD_sub hq' hF' (mem_ball_zero_iff.1 hx).le]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have b1 := cs_bound h1 h2 (mul_nonneg hκ hδ) (mul_nonneg hκ hBq)
    (by rw [mul_pow]; exact h1b.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))
    (by rw [mul_pow]; exact h2b.trans (mul_le_mul_of_nonneg_left hqb (sq_nonneg _)))
  have b2 := cs_bound h3 h4 (mul_nonneg hκ hA0) (mul_nonneg hκ hδ)
    (by rw [mul_pow]; exact h3b.trans (mul_le_mul_of_nonneg_left hFb (sq_nonneg _)))
    (by rw [mul_pow]; exact h4b.trans (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)))
  calc _ ≤ κ * δ * (κ * Bq) + κ * A0 * (κ * δ) := add_le_add b1 b2
    _ = κ ^ 2 * (Bq + A0) * δ := by ring
