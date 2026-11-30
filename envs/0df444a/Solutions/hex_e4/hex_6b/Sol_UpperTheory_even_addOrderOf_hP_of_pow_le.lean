-- Prove2me | solution 1 for UpperTheory.even_addOrderOf_hP_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:07:43.12905+00:00
-- url     : https://prove2.me/submissions/bb7664d7-f245-4bb7-8614-ecb51ae29c87

import Mathlib
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5d.hex_78.Thm_Formalism_HC_Frame_addOrderOf_h_dvd
import Theorems.hex_8b.hex_50.Thm_Formalism_HC_Frame_addOrderOf_h_dvd_two_pow
import Theorems.hex_17.hex_f9.Thm_Formalism_HC_Frame_o_nsmul_of_h_eq_zero
import Theorems.hex_9f.hex_b7.Thm_Formalism_HC_Frame_o_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
namespace UpperTheory
theorem _root_.solution :
    (∀ (R : Ranks) (t : R.A), Odd (addOrderOf t) → R.toFrame.h t = 0 ∧ addOrderOf t ∣ R.toFrame.o) ∧
    ∀ (D : D7) (L : SizeData₂ D) (p : ℕ), L.sc.x ^ (L.sc.eps / 4) ≤ (addOrderOf (hP D p) : ℝ) → Even (addOrderOf (hP D p)) := by
  have key : ∀ (R : Ranks) (t : R.A), Odd (addOrderOf t) →
      R.toFrame.h t = 0 ∧ addOrderOf t ∣ R.toFrame.o := by
    intro R t ho
    have h1 := R.toFrame.addOrderOf_h_dvd t
    have h2 := R.toFrame.addOrderOf_h_dvd_two_pow t
    have hcop : Nat.Coprime (addOrderOf t) (2 ^ R.toFrame.e) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ho)
    have h3 : addOrderOf (R.toFrame.h t) = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
    have h0 : R.toFrame.h t = 0 := AddMonoid.addOrderOf_eq_one_iff.1 h3
    exact ⟨h0, addOrderOf_dvd_iff_nsmul_eq_zero.2 (R.toFrame.o_nsmul_of_h_eq_zero h0)⟩
  refine ⟨key, fun D L p hx => ?_⟩
  by_contra hne
  have hd := (key D.R (hP D p) (Nat.not_even_iff_odd.1 hne)).2
  have hle : addOrderOf (hP D p) ≤ D.R.toFrame.o := Nat.le_of_dvd D.R.toFrame.o_pos hd
  have hle' : (addOrderOf (hP D p) : ℝ) ≤ (D.R.o : ℝ) := by exact_mod_cast hle
  have hlt : L.sc.x ^ (L.sc.eps / 100) < L.sc.x ^ (L.sc.eps / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt L.sc.one_lt_alt (by linarith [L.sc.eps_pos])
  linarith [L.o_tie]
end UpperTheory
