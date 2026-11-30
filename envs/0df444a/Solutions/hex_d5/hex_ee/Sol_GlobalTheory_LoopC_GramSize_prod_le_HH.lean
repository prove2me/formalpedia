-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.prod_le_HH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:13:59.917688+00:00
-- url     : https://prove2.me/submissions/d521a550-68a7-4f39-98c9-cee627d55574

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
import Theorems.hex_15.hex_5a.Thm_P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4
import Theorems.hex_7b.hex_0b.Thm_GlobalTheory_LoopC_GramSize_one_le_locSize
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution (D : D7) (b C x : ℝ) (hb : 1 ≤ b) (Z : GramM D) (hx : x ≤ 2 * C ^ 2 * (D.R.m : ℝ) ^ 3)
    (X : D.what₂.Tau → ℝ) (h0 : ∀ τ, 0 ≤ X τ) (h : ∀ τ, X τ ≤ b ^ x * locSize D b C Z τ ^ 2) :
    ∏ τ, X τ ≤ HHZ D b C Z ^ 2 := by
  obtain ⟨hcard, -, -, -, -, -, -, -, -, -⟩ := GlobalTheory.real_places_facts D
  have hb0 : 0 < b := by linarith
  have hS : 1 ≤ sizeZ D b C Z := by
    unfold sizeZ
    exact GlobalTheory.LoopC.GramSize.one_le_prod'' _ _ (fun τ _ => one_le_locSize D b C Z τ)
  have hsz : sizeZ D b C Z = ∏ τ, locSize D b C Z τ := rfl
  calc ∏ τ, X τ ≤ ∏ τ, (b ^ x * locSize D b C Z τ ^ 2) :=
        Finset.prod_le_prod (fun τ _ => h0 τ) (fun τ _ => h τ)
    _ = b ^ (x * D.R.f) * sizeZ D b C Z ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, Finset.prod_pow, ← hsz,
          ← Real.rpow_natCast (b ^ x) D.R.f, ← Real.rpow_mul hb0.le]
    _ ≤ b ^ (2 * C ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) * sizeZ D b C Z ^ 8 := by
        apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb
          (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)))
          (pow_le_pow_right₀ hS (by norm_num)) (by positivity) (Real.rpow_pos_of_pos hb0 _).le
    _ = HHZ D b C Z ^ 2 := by
        unfold HHZ
        rw [mul_pow, ← Real.rpow_mul hb0.le,
          ← Real.rpow_natCast (b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * (D.R.m : ℝ)))) 2,
          ← Real.rpow_mul hb0.le, ← pow_mul]
        congr 1
        congr 1
        push_cast
        ring
end GlobalTheory.LoopC.GramSize
