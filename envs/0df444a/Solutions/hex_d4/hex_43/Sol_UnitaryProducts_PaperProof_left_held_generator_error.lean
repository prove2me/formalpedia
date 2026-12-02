-- Prove2me | solution 1 for UnitaryProducts.PaperProof.left_held_generator_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:38.264698+00:00
-- url     : https://prove2.me/submissions/1d282a4e-4a0e-498d-b17e-f79faf4662a6

module
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_36.hex_ba.Def_UnitaryProducts_PaperProof_LeftHeld
public import Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le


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
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖ ≤ D / T := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by norm_num))
  have hf0 : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ht.1
  have hfloor := Int.floor_le t
  have hfrac : t - (⌊t⌋ : ℝ) ≤ 1 := (Int.fract_lt_one t).le
  have hs : (⌊t⌋ : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hf0 hTr.le, (div_le_one hTr).mpr (hfloor.trans ht.2)⟩
  have htime : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩
  have hbound := norm_sub_le_of_derivWithin_le hd hD _ hs _ htime
  rw [← sub_div, abs_div, abs_of_nonneg (sub_nonneg.mpr hfloor), abs_of_pos hTr] at hbound
  calc
    _ ≤ D * ((t - (⌊t⌋ : ℝ)) / T) := hbound
    _ ≤ D * (1 / T) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hfrac hTr.le) hD0
    _ = D / T := by ring
end UnitaryProducts.PaperProof
