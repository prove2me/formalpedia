-- Prove2me | solution 1 for formB_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:41.425998+00:00
-- url     : https://prove2.me/submissions/31f64e95-15b0-40d8-8b2a-fdc2be81f1ba

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4a.hex_13.Thm_memLp_greenPotD
public import Theorems.hex_ff.hex_53.Thm_greenPotD_sub
public import Theorems.hex_18.hex_20.Thm_cs_bound
public import Theorems.hex_4f.hex_69.Thm_integral_sq_weight_greenPotD_le
public import Theorems.hex_d5.hex_99.Thm_measurable_one_fun
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {F F' q q' : ℂ → ℝ} (hF : MemLp F 2 (volume.restrict (ball (0 : ℂ) 1))) (hF' : MemLp F' 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hq' : MemLp q' 2 (volume.restrict (ball (0 : ℂ) 1))) (hFm : StronglyMeasurable F)
    (hqm : StronglyMeasurable q) {A0 Bq δ : ℝ} (hA0 : 0 ≤ A0) (hBq : 0 ≤ Bq) (hδ : 0 ≤ δ)
    (hFb : ∫ x in ball (0 : ℂ) 1, F' x ^ 2 ≤ A0 ^ 2) (hqb : ∫ x in ball (0 : ℂ) 1, q x ^ 2 ≤ Bq ^ 2)
    (hd : ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 ≤ δ ^ 2)
    (hd' : ∫ x in ball (0 : ℂ) 1, (q' x - F' x) ^ 2 ≤ δ ^ 2) :
    |formB q' q - formB F' F| ≤
      √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const * (Bq + A0) * δ := by
  set κ := √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const
  have hκ : 0 ≤ κ := by positivity
  have hone : ∀ η ∈ ball (0 : ℂ) 1, |(fun _ : ℂ => (1 : ℝ)) η| ≤ 1 := fun _ _ => by simp
  obtain ⟨hGq, hGqb⟩ := integral_sq_weight_greenPotD_le measurable_one_fun hone hq hqm
  obtain ⟨hGd, hGdb⟩ := integral_sq_weight_greenPotD_le (r := fun y => q y - F y)
    measurable_one_fun hone (hq.sub hF)
    (hqm.sub hFm)
  have hGq' : MemLp (greenPotD q) 2 (volume.restrict (ball (0 : ℂ) 1)) := memLp_greenPotD hq hqm
  have hGd' : MemLp (greenPotD (fun y => q y - F y)) 2 (volume.restrict (ball (0 : ℂ) 1)) := memLp_greenPotD (hq.sub hF) (hqm.sub hFm)
  have hGqb' : ∫ x in ball (0 : ℂ) 1, greenPotD q x ^ 2 ≤ κ ^ 2 * ∫ x in ball (0 : ℂ) 1, q x ^ 2 :=
    (Eq.le (by simp)).trans (hGqb.trans_eq (by simp only [κ]; ring))
  have hGdb' : ∫ x in ball (0 : ℂ) 1, greenPotD (fun y => q y - F y) x ^ 2 ≤
      κ ^ 2 * ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 :=
    (Eq.le (by simp)).trans (hGdb.trans_eq (by simp only [κ]; ring))
  have e : formB q' q - formB F' F =
      (∫ x in ball (0 : ℂ) 1, (q' x - F' x) * greenPotD q x) +
        ∫ x in ball (0 : ℂ) 1, F' x * greenPotD (fun y => q y - F y) x := by
    unfold formB
    rw [← integral_add (f := fun x => (q' x - F' x) * greenPotD q x)
        (g := fun x => F' x * greenPotD (fun y => q y - F y) x)
        ((hq'.sub hF').integrable_mul hGq') (hF'.integrable_mul hGd'),
      ← integral_sub (f := fun x => q' x * greenPotD q x) (g := fun x => F' x * greenPotD F x)
        (hq'.integrable_mul hGq') (hF'.integrable_mul (memLp_greenPotD hF hFm))]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [greenPotD_sub hq hF (mem_ball_zero_iff.1 hx).le]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have b1 := cs_bound (hq'.sub hF') hGq' hδ (mul_nonneg hκ hBq) hd' (by
    refine hGqb'.trans ?_
    rw [mul_pow κ]
    exact mul_le_mul_of_nonneg_left hqb (sq_nonneg _))
  have b2 := cs_bound hF' hGd' hA0 (mul_nonneg hκ hδ) hFb (by
    refine hGdb'.trans ?_
    rw [mul_pow κ]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  calc _ ≤ δ * (κ * Bq) + A0 * (κ * δ) := add_le_add b1 b2
    _ = κ * (Bq + A0) * δ := by ring
