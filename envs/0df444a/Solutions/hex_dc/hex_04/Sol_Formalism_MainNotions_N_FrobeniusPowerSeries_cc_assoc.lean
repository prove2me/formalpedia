-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.cc_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:28:04.578128+00:00
-- url     : https://prove2.me/submissions/a85d1a35-6bdf-47e7-a283-9c80fc57ccd0

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
import Theorems.hex_33.hex_f8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zero_lt_one__0d6f370731b5
import Theorems.hex_06.hex_a1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_val_eq_zero_of_sub_one
import Theorems.hex_13.hex_b2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_zpow_val_zero
import Theorems.hex_e1.hex_26.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_ne_zero_of_val_zero
import Theorems.hex_08.hex_88.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_chi_pow_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {LL O : Type*} [Field LL] [CommRing O] [Algebra O LL] (v : AddValuation LL (WithTop ℚ))
    (l : ℕ) [Fact l.Prime] (hl2 : l ≠ 2) (hvl : v (l : LL) = 1)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (hOv : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    (hinj : Function.Injective (algebraMap O LL))
    (u : Oˣ) (hu : v (algebraMap O LL (u : O) - 1) = 1)
    (cc : ℤ → O) (hcc : ∀ m : ℤ, (-(l : O)) * cc m = ((u ^ (-m) : Oˣ) : O) - 1) :
    ∀ j j' : ℤ, j ≠ j' → Associated (cc j - cc j') ((l : O) ^ padicValInt l (j - j')) := by
  intro j j' hjj
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = algebraMap O LL (u : O) := ⟨_, rfl⟩
  rw [← hχdef] at hu
  have hχ0 : v χ = 0 := LemGA.val_eq_zero_of_sub_one v (by rw [hu]; exact LemGA.zero_lt_one')
  have hne : χ ≠ 0 := LemGA.ne_zero_of_val_zero v hχ0
  have hmap : ∀ m : ℤ, algebraMap O LL ((u ^ m : Oˣ) : O) = χ ^ m := by
    intro m
    have h1 := Units.coe_map (algebraMap O LL).toMonoidHom (u ^ m)
    rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at h1
    rw [hχdef]
    exact h1.symm
  have hX : -(l : LL) * algebraMap O LL (cc j - cc j') = χ ^ (-j) - χ ^ (-j') := by
    have a1 := congrArg (algebraMap O LL) (hcc j)
    have a2 := congrArg (algebraMap O LL) (hcc j')
    rw [map_mul, map_neg, map_natCast, map_sub, map_one, hmap] at a1 a2
    rw [map_sub, mul_sub, a1, a2]; ring
  have hR : χ ^ (-j) - χ ^ (-j') = χ ^ (-j') * (χ ^ (j' - j) - 1) := by
    rw [mul_sub, mul_one, ← zpow_add₀ hne, show -j' + (j' - j) = -j by ring]
  have hpv : padicValInt l (j' - j) = padicValInt l (j - j') := by
    unfold padicValInt; rw [← Int.natAbs_neg, neg_sub]
  set k := padicValInt l (j - j') with hkdef
  have hjj' : j' - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjj)
  have hvX : v (algebraMap O LL (cc j - cc j')) = (k : WithTop ℚ) := by
    have h1 := congrArg v hX
    rw [hR, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_neg, hvl,
      LemGA.zpow_val_zero v hχ0 hne, zero_add, chi_pow_val v l hl2 hvl χ hu (j' - j) hjj', hpv,
      Nat.cast_add, Nat.cast_one] at h1
    exact WithTop.add_left_cancel WithTop.one_ne_top h1
  obtain ⟨XL, hXL⟩ : ∃ XL, XL = algebraMap O LL (cc j - cc j') := ⟨_, rfl⟩
  rw [← hXL] at hvX
  have hYL : algebraMap O LL ((l : O) ^ k) = (l : LL) ^ k := by rw [map_pow, map_natCast]
  have hvY : v ((l : LL) ^ k) = (k : WithTop ℚ) := by rw [AddValuation.map_pow, hvl, nsmul_one]
  have hXne : XL ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at hvX; exact WithTop.natCast_ne_top k hvX.symm
  have hYne : (l : LL) ^ k ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at hvY; exact WithTop.natCast_ne_top k hvY.symm
  have hq1 : v ((l : LL) ^ k / XL) = 0 := by
    have h1 : v ((l : LL) ^ k / XL * XL) = v ((l : LL) ^ k) := by rw [div_mul_cancel₀ _ hXne]
    rw [AddValuation.map_mul, hvX, hvY] at h1
    exact WithTop.add_right_cancel (WithTop.natCast_ne_top k) (h1.trans (zero_add _).symm)
  have hq2 : v (XL / (l : LL) ^ k) = 0 := by
    have h1 : v (XL / (l : LL) ^ k * (l : LL) ^ k) = v XL := by rw [div_mul_cancel₀ _ hYne]
    rw [AddValuation.map_mul, hvX, hvY] at h1
    exact WithTop.add_right_cancel (WithTop.natCast_ne_top k) (h1.trans (zero_add _).symm)
  obtain ⟨w0, hw0⟩ := hOv _ (le_of_eq hq1.symm)
  obtain ⟨w1, hw1⟩ := hOv _ (le_of_eq hq2.symm)
  have h01 : w0 * w1 = 1 := hinj (by
    rw [map_mul, hw0, hw1, map_one, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hXne hYne)])
  refine ⟨⟨w0, w1, h01, by rw [mul_comm]; exact h01⟩, ?_⟩
  apply hinj
  show algebraMap O LL ((cc j - cc j') * w0) = algebraMap O LL ((l : O) ^ k)
  rw [map_mul, ← hXL, hw0, hYL, mul_div_cancel₀ _ hXne]
end Formalism.MainNotions.N.FrobeniusPowerSeries
