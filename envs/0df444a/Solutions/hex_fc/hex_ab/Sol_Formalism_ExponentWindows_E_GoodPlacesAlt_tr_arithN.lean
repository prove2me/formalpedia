-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.tr_arithN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:51.285461+00:00
-- url     : https://prove2.me/submissions/811995b9-303f-44ea-a210-e2f5f2dca9f7

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a0.hex_7b.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_tr_arithZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (l D y M r a sg : ℕ) (hl : 3 ≤ l) (hD : 1 ≤ D)
    (hs : (y * D + M) * l ≤ sg * (D * (l - 1) ^ 2)) (ha : (l - 1) * a ≤ l * r) (hsa : sg < a) :
    ∃ e : ℕ, (l - 1) * r = y + ((a - sg) + e) ∧ M ≤ D * e := by
  obtain ⟨lam, rfl⟩ : ∃ lam, l = lam + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hs ha ⊢
  have hz := tr_arithZ lam D y M r a sg (by exact_mod_cast (by omega : 2 ≤ lam))
    (by exact_mod_cast hD) (by exact_mod_cast hs) (by exact_mod_cast ha) (by exact_mod_cast hsa)
  have hZ : (0 : ℤ) ≤ (lam : ℤ) * r - y - a + sg := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : (D : ℤ) * ((lam : ℤ) * r - y - a + sg) < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast hD) hneg
    have hM : (0 : ℤ) ≤ M := by positivity
    linarith
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hZ
  refine ⟨e, ?_, ?_⟩
  · have : ((lam * r : ℕ) : ℤ) = ((y + ((a - sg) + e) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hsa.le]
      linarith
    exact_mod_cast this
  · rw [he] at hz
    exact_mod_cast hz
end Formalism.ExponentWindows.E.GoodPlacesAlt
