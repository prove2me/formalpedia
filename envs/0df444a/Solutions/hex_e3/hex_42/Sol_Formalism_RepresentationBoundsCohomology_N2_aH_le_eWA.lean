-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.aH_le_eWA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:39:08.91574+00:00
-- url     : https://prove2.me/submissions/9daa1222-8330-49ea-8cd2-ba193e616e81

import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_a9.hex_d3.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Window
import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (H : ℕ) :
    (H + (ℓ - 2)) / (ℓ - 1) + padicValNat ℓ ((H + (ℓ - 2)) / (ℓ - 1)).factorial ≤ eWA ℓ H := by
  set a := (H + (ℓ - 2)) / (ℓ - 1) with ha
  have hp := (Fact.out : ℓ.Prime)
  have hℓ3 : 3 ≤ ℓ := by have := hp.two_le; omega
  have hv : (ℓ - 1) * padicValNat ℓ a.factorial ≤ a := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have haH : (ℓ - 1) * a ≤ H + (ℓ - 2) := Nat.mul_div_le (H + (ℓ - 2)) (ℓ - 1)
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hvR : ((ℓ : ℝ) - 1) * (padicValNat ℓ a.factorial : ℝ) ≤ a := by
    rw [← hcast]; exact_mod_cast hv
  have haR : ((ℓ : ℝ) - 1) * (a : ℝ) ≤ (H : ℝ) + ((ℓ : ℝ) - 1) - 1 := by
    have h0 : ((ℓ - 1 : ℕ) : ℝ) * (a : ℝ) ≤ (H : ℝ) + ((ℓ - 2 : ℕ) : ℝ) := by exact_mod_cast haH
    rw [hcast, hcast2] at h0
    linarith
  have hL : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    linarith
  have hlog : 0 ≤ Real.logb ℓ ((H : ℝ) + 1) :=
    Real.logb_nonneg (by exact_mod_cast hp.one_lt) (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have key : ((ℓ : ℝ) - 1) ^ 2 * ((a : ℝ) + (padicValNat ℓ a.factorial : ℝ)) ≤
      (H : ℝ) * ℓ + ((ℓ : ℝ) - 1) ^ 2 - 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hvR hL.le, mul_le_mul_of_nonneg_left haR (by linarith : (0 : ℝ) ≤ ℓ)]
  have hL2 : 0 < ((ℓ : ℝ) - 1) ^ 2 := by positivity
  have h1 : (a : ℝ) + (padicValNat ℓ a.factorial : ℝ) ≤
      ((H : ℝ) * ℓ + ((ℓ : ℝ) - 1) ^ 2 - 1) / ((ℓ : ℝ) - 1) ^ 2 := by
    rw [le_div_iff₀ hL2]; linarith [key]
  have h2 : ((H : ℝ) * ℓ + ((ℓ : ℝ) - 1) ^ 2 - 1) / ((ℓ : ℝ) - 1) ^ 2 ≤ (H : ℝ) * ℓ / ((ℓ : ℝ) - 1) ^ 2 + 1 := by
    rw [div_le_iff₀ hL2, add_mul, div_mul_cancel₀ _ hL2.ne']
    linarith
  unfold eWA
  apply Nat.le_floor
  push_cast
  linarith
end Formalism.RepresentationBoundsCohomology.N2
