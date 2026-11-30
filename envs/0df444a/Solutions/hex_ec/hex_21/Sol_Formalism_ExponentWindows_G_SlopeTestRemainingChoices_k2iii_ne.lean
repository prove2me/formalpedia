-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.k2iii_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:26:06.952197+00:00
-- url     : https://prove2.me/submissions/c6504919-66af-4ed3-b091-9bd10757efbf

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_59.hex_00.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_bc_iff
import Theorems.hex_11.hex_01.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_q_tD
import Theorems.hex_3a.hex_9b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_pow
import Theorems.hex_05.hex_e3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_eig_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s : ℕ) (hℓ : 0 < ℓ) (h1 : Lev.FiniteOrderFixed ℓ s) (hV : Lev.FactV)
    (X' : Submodule LL D) (i : ℤ) (hi : i ≠ 0) (v : Ks ⊗[LL] D)
    (h : Ti Lev D i v - v ∈ X'.baseChange Ks) : v ∈ X'.baseChange Ks := by
  rw [mem_bc_iff] at h ⊢
  have hT : tD (D ⧸ X') Lev.σ ^ (ℓ ^ s) = 1 := tD_pow Lev.σ (ℓ ^ s) h1.1
  have hc : ((Lev.u ^ i : LLˣ) : LL) ^ (ℓ ^ s) ≠ 1 := by
    intro heq
    apply hV (i * ((ℓ ^ s : ℕ) : ℤ)) (mul_ne_zero hi (Nat.cast_ne_zero.mpr (pow_pos hℓ s).ne'))
    rw [zpow_mul, zpow_natCast]
    exact Units.val_eq_one.mp (by rw [Units.val_pow_eq_pow_val]; exact heq)
  apply eig_zero (tD (D ⧸ X') Lev.σ) (ℓ ^ s) _ hT hc
  have e : (X'.mkQ).lTensor Ks (Ti Lev D i v) =
      ((Lev.u ^ i : LLˣ) : LL) • tD (D ⧸ X') Lev.σ ((X'.mkQ).lTensor Ks v) := by
    show (X'.mkQ).lTensor Ks (((Lev.u ^ i : LLˣ) : LL) • tD D Lev.σ v) = _
    rw [map_smul, q_tD]
  rw [← e]
  rw [map_sub] at h
  exact sub_eq_zero.mp h
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
