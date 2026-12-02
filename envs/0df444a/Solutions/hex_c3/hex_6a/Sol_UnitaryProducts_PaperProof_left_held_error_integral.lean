-- Prove2me | solution 1 for UnitaryProducts.PaperProof.left_held_error_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:40.535178+00:00
-- url     : https://prove2.me/submissions/86277b10-4f03-4784-a32b-10b1638c163c

module
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_36.hex_ba.Def_UnitaryProducts_PaperProof_LeftHeld
public import Theorems.hex_d4.hex_43.Thm_UnitaryProducts_PaperProof_left_held_generator_error
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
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
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D) :
    ∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖ ≤ D := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let G := fun t : ℝ ↦ H ((⌊t⌋ : ℝ) / T)
  have hGr : IsRegulated G 0 T := by
    have haux : IsRegulated G (↑(0 : ℕ)) (↑T) := by
      apply piecewise_regulated G (fun j : ℕ ↦ (j : ℝ))
        (fun j ↦ H ((j : ℝ) / T)) T
      intro j _ t ht
      have hf : ⌊t⌋ = (j : ℤ) := by
        apply Int.floor_eq_iff.mpr
        simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using
          (show (j : ℝ) ≤ t ∧ t < ((j + 1 : ℕ) : ℝ) from ⟨ht.1.le, ht.2⟩)
      simp only [G, hf, Int.cast_natCast]
    simpa only [Nat.cast_zero] using haux
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hKc : ContinuousOn (fun t ↦ H (t / T)) (Icc (0 : ℝ) T) :=
    hc.comp (continuous_id.div_const (T : ℝ)).continuousOn
      (fun _ ht ↦ ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩)
  have hi := ((regulated_of_continuousOn hKc).intervalIntegrable_on hTr.le).sub
    (hGr.intervalIntegrable_on hTr.le)
  calc
    _ ≤ ∫ _t in (0 : ℝ)..T, D / T := intervalIntegral.integral_mono_on
      hTr.le hi.norm intervalIntegrable_const (fun _ ht ↦ left_held_generator_error hT hd hD ht)
    _ = D := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
end UnitaryProducts.PaperProof
