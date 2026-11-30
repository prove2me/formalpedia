-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Pre_conv_mul_2a8b35e33173
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:15.08379+00:00
-- url     : https://prove2.me/submissions/c33cb9f7-93cf-426a-8c04-d6b2cd60c6a4

import Mathlib
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
import Definitions.hex_b3.hex_e6.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpSplit
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6d.hex_43.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_cancel_c7242dcbe71b
import Theorems.hex_12.hex_d6.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_mul_2faf899f5161
import Theorems.hex_8e.hex_36.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_fact_sum_13bdceabcbce
import Theorems.hex_8d.hex_a9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_liftL_bL_2b6d77b48bff
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open FubiniStudyChowHeightFormula₂.Adr.Pre
open GlobalTheory.PDA.Model TensorProduct
namespace FubiniStudyChowHeightFormula₂.Adr.Pre
theorem _root_.solution {B : Type} [CommRing B] (c c' : ℕ → B) (h0 : c 0 = 1)
    (hm : ∀ m n, c m * c n = ((m + n).choose m : B) * c (m + n)) (h0' : c' 0 = 1)
    (hm' : ∀ m n, c' m * c' n = ((m + n).choose m : B) * c' (m + n)) (m n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, c p.1 * c' p.2) *
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * c' p.2) =
      ((m + n).choose m : B) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + n), c p.1 * c' p.2 := by
  obtain ⟨iL, hiL⟩ : ∃ f : ↥L →ₐ[ℤ] ↥L ⊗[ℤ] ↥L, f = Algebra.TensorProduct.includeLeft (S := ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨iR, hiR⟩ : ∃ f : ↥L →ₐ[ℤ] ↥L ⊗[ℤ] ↥L, f = Algebra.TensorProduct.includeRight :=
    ⟨_, rfl⟩
  have hu0 : iL (bL 0) = 1 := by rw [bL_zero, map_one]
  have hv0 : iR (bL 0) = 1 := by rw [bL_zero, map_one]
  have hum : ∀ a b : ℕ, iL (bL a) * iL (bL b) =
      ((a + b).choose a : ↥L ⊗[ℤ] ↥L) * iL (bL (a + b)) := by
    intro a b
    rw [← map_mul, bL_mul, map_mul, map_natCast]
  have hvm : ∀ a b : ℕ, iR (bL a) * iR (bL b) =
      ((a + b).choose a : ↥L ⊗[ℤ] ↥L) * iR (bL (a + b)) := by
    intro a b
    rw [← map_mul, bL_mul, map_mul, map_natCast]
  have fu := fact_mul _ hu0 hum
  have fv := fact_mul _ hv0 hvm
  have fs := fact_sum _ _ _ _ fu fv
  have key : ∀ a b : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, iL (bL p.1) * iR (bL p.2)) *
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, iL (bL p.1) * iR (bL p.2)) =
        ((a + b).choose a : ↥L ⊗[ℤ] ↥L) *
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (a + b), iL (bL p.1) * iR (bL p.2) := by
    intro a b
    have hC : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      simpa using this
    apply cancel (n := a.factorial * b.factorial) (by positivity)
    calc _ = ((a.factorial : ↥L ⊗[ℤ] ↥L) *
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, iL (bL p.1) * iR (bL p.2)) *
            ((b.factorial : ↥L ⊗[ℤ] ↥L) *
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, iL (bL p.1) * iR (bL p.2)) := by
            push_cast
            ring
      _ = (((a + b).choose a * a.factorial * b.factorial : ℕ) : ↥L ⊗[ℤ] ↥L) *
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (a + b), iL (bL p.1) * iR (bL p.2) := by
            rw [fs a, fs b, ← pow_add, hC, fs (a + b)]
      _ = _ := by
            push_cast
            ring
  have := congrArg (Algebra.TensorProduct.productMap (liftL c h0 hm) (liftL c' h0' hm')) (key m n)
  subst hiL hiR
  simpa [map_sum, map_mul, map_natCast, liftL_bL] using this
end FubiniStudyChowHeightFormula₂.Adr.Pre
