-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.mul_mod_pred_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:43:57.7653+00:00
-- url     : https://prove2.me/submissions/de8fd4e3-ab1d-4cd2-b7a0-43cb3cc21250

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {A B a : ℕ} (ha : a < A * B - 1) :
    A * a % (A * B - 1) + (A * B - 1) * (a / B) = A * a := by
  obtain ⟨M, hM⟩ : ∃ M, A * B = M + 1 := ⟨A * B - 1, by omega⟩
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · simp at hM
    · exact h
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with rfl | h
    · simp at hM
    · exact h
  rw [hM, Nat.add_sub_cancel] at ha ⊢
  have hw : a / B < A := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm]; omega
  have hu : a % B < B := Nat.mod_lt _ hB
  have h3 := Nat.div_add_mod a B
  set w := a / B
  set u := a % B
  have h4 : A * a = A * u + w + M * w := by
    rw [← h3]
    calc A * (B * w + u) = (A * B) * w + A * u := by ring
      _ = (M + 1) * w + A * u := by rw [hM]
      _ = A * u + w + M * w := by ring
  have h5 : A * u + A ≤ M + 1 := by
    rw [← hM]
    calc A * u + A = A * (u + 1) := by ring
      _ ≤ A * B := Nat.mul_le_mul_left _ hu
  have h6 : A * u + w < M := by
    by_contra hcon
    have e1 : w + 1 = A := by omega
    have e2 : A * (u + 1) = A * B := by
      rw [hM, mul_add, mul_one]; omega
    have e3 : u + 1 = B := Nat.eq_of_mul_eq_mul_left hA e2
    have e4 : a + 1 = M + 1 := by
      rw [← hM, ← h3, ← e1]
      calc B * w + u + 1 = B * w + (u + 1) := by ring
        _ = B * w + B := by rw [e3]
        _ = (w + 1) * B := by ring
    omega
  rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h6]
end DiscreteGroups.sglob.Stick
