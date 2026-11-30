-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.kapExpWin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:41:09.930457+00:00
-- url     : https://prove2.me/submissions/afd5de38-1348-4ab9-958f-162f776e4d15

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_74.hex_15.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_winSum
import Theorems.hex_0f.hex_3d.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_card_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution (ℓ E : ℕ) (JS : Finset ℤ) (K : ℕ) (a : Fin K → ℤ) (y : Fin K → ℕ) (R : ℕ)
    (hp : ℓ.Prime) (h : InWindows JS K a y R) : (kapExp ℓ E JS : ℝ) ≤ kapWin ℓ E K y R := by
  have hw := winSum ℓ JS K a y R hp h
  have hc := card_le h
  have hsplit : (∑ i ∈ JS.erase 0, (1 + E + padicValInt ℓ i) : ℕ) =
      (JS.erase 0).card * (1 + E) + ∑ i ∈ JS.erase 0, padicValInt ℓ i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  unfold kapExp kapWin
  rw [hsplit]
  push_cast at hw ⊢
  have hc' : ((JS.erase 0).card : ℝ) ≤ ∑ m, (y m : ℝ) := by exact_mod_cast hc
  have hpos : (0 : ℝ) ≤ 1 + (E : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hc' hpos
  have hl : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    linarith
  have he : (∑ m, (y m : ℝ)) / ((ℓ : ℝ) - 1) = 1 / ((ℓ : ℝ) - 1) * ∑ m, (y m : ℝ) := by ring
  rw [he] at hw
  nlinarith
end Formalism.ExponentWindows.E.PolynomialValuationLemmas
