-- Prove2me | solution 1 for RamanujanNested.rollUp_radicand_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:56.173568+00:00
-- url     : https://prove2.me/submissions/beefe50a-13bf-4d0a-b094-78b2def15466

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Theorems.hex_19.hex_df.Thm_RamanujanNested_one_le_rStar
public import Theorems.hex_bc.hex_c0.Thm_RamanujanNested_rollUp_bounded


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {A Aneg T : ℝ} (hA : 0 ≤ A) (hAneg : 0 ≤ Aneg)
    (hbound : Aneg ≤ 1 / rStar A) (hT0 : 0 ≤ T) (hTA : T ≤ rStar A) :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, -Aneg ≤ a k) → (∀ k, a k ≤ A) →
      0 ≤ 1 + a 1 * rollUp (fun k => a (k + 1)) T d := by
  intro d a ha_lo ha_hi
  have hrStar_pos : 0 < rStar A := lt_of_lt_of_le one_pos (one_le_rStar hA)
  have hshift_le : ∀ k, (fun k => a (k + 1)) k ≤ A := fun k => ha_hi (k + 1)
  obtain ⟨hlo, hhi⟩ := rollUp_bounded hA hT0 hTA d (fun k => a (k + 1)) hshift_le
  set inner := rollUp (fun k => a (k + 1)) T d with hinner_def
  have ha1_lo : -Aneg ≤ a 1 := ha_lo 1
  have hne : rStar A ≠ 0 := ne_of_gt hrStar_pos
  have hAneg1 : Aneg * rStar A ≤ 1 := by
    have h1 : Aneg * rStar A ≤ (1 / rStar A) * rStar A :=
      mul_le_mul_of_nonneg_right hbound (le_of_lt hrStar_pos)
    have h2 : (1 / rStar A) * rStar A = 1 := one_div_mul_cancel hne
    linarith [h1, h2]
  have hworst : -Aneg * inner ≤ a 1 * inner := mul_le_mul_of_nonneg_right ha1_lo hlo
  have hAneginner : Aneg * inner ≤ Aneg * rStar A :=
    mul_le_mul_of_nonneg_left hhi hAneg
  nlinarith [hworst, hAneginner, hAneg1]
end RamanujanNested
