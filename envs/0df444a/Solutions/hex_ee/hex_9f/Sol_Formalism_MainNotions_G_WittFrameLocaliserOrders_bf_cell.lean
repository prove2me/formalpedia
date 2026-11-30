-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:51:38.712088+00:00
-- url     : https://prove2.me/submissions/6b860a61-132c-4115-b1f7-e4ec65fae3f9

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_8a.hex_6c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) (s : ℕ) (q : ℤ)
    (hb : b = (n' : ℤ) * q + (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u)) (hs : s < n' / ((6 * r + 1) * u)) {c : ℕ}
    (h1 : 1 ≤ c) (h2 : c ≤ 6 * r + 1) (he : Even c) :
    (bf_tp TT u b c % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s c := by
  obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
  obtain ⟨⟨lo, hi, _, _⟩, _⟩ := bf_tp_spec TT r u h h1 h2 he
  have hsn : (s + 1) * ((6 * r + 1) * u) ≤ n' :=
    le_trans (Nat.mul_le_mul_right _ hs) (Nat.div_mul_le_self _ _)
  have hsn' : (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) + ((6 * r + 1 : ℕ) : ℤ) * u ≤ n' := by
    have := (Nat.cast_le (α := ℤ)).2 hsn
    push_cast at this ⊢
    linarith
  have hcu := bf_cu h2 u
  have hcast : ((c0 + 1 : ℕ) : ℤ) * u = (c0 : ℤ) * u + u := by push_cast; ring
  have hs0 : (0 : ℤ) ≤ (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) := by positivity
  have hc0 : (0 : ℤ) ≤ (c0 : ℤ) * u := by positivity
  have hz0 : 0 ≤ bf_tp TT u b (c0 + 1) - (n' : ℤ) * q := by rw [hcast] at lo; linarith
  have hz1 : bf_tp TT u b (c0 + 1) - (n' : ℤ) * q < n' := by linarith
  have hmod : bf_tp TT u b (c0 + 1) % (n' : ℤ) = bf_tp TT u b (c0 + 1) - (n' : ℤ) * q := by
    have h3 : bf_tp TT u b (c0 + 1) = (bf_tp TT u b (c0 + 1) - (n' : ℤ) * q) + (n' : ℤ) * q := by ring
    conv_lhs => rw [h3]
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hz0 hz1
  rw [hmod]
  unfold Formalism.G0.cell
  rw [mem_Ico, Nat.add_sub_cancel, Int.le_toNat hz0, Int.toNat_lt hz0]
  constructor
  · push_cast
    rw [hcast] at lo
    push_cast at lo hb
    linarith
  · push_cast
    push_cast at hi hb
    linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
