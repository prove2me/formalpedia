-- Prove2me | solution 1 for A166944Research.a166944_room_quantum
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T09:53:14.663135+00:00
-- url     : https://prove2.me/submissions/b6fe25f4-1034-44b3-97a5-667b90e0b25a

import Definitions.hex_16.hex_d8.Def_a166944_moving_horizon
import Theorems.hex_76.hex_8e.Thm_A166944Research_a166944_event_dvd_next_horizon

namespace A166944Research
private theorem local_d_eq (j : Nat) :
    d (j + 2) = if (j + 2) % 2 = 0 then Nat.gcd (j + 2) (a (j + 1))
      else Nat.gcd j (a (j + 1)) := by
  unfold d
  simp only [show j + 2 - 1 = j + 1 by omega, a, Nat.add_sub_cancel]
  split <;> omega

private theorem local_odd_of_dvd {g x : Nat} (hx : x % 2 = 1) (hg : g ∣ x) :
    g % 2 = 1 := by
  obtain ⟨k, rfl⟩ := hg
  rw [Nat.mul_mod] at hx
  by_contra! hh
  have hzero : g % 2 = 0 := by omega
  simp [hzero] at hx

private theorem local_a_bounds (n : Nat) : n + 2 ≤ a (n + 2) ∧ a (n + 2) % 2 = (n + 2) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hle, hpar⟩ := ih
    change n + 3 ≤ a (n + 3) ∧ a (n + 3) % 2 = (n + 3) % 2
    change n + 3 ≤ (if (n + 3) % 2 = 0 then a (n + 2) + Nat.gcd (n + 3) (a (n + 2))
                    else a (n + 2) + Nat.gcd (n + 1) (a (n + 2))) ∧ _
    rw [show a (n + 3) = (if (n + 3) % 2 = 0 then a (n + 2) + Nat.gcd (n + 3) (a (n + 2))
                    else a (n + 2) + Nat.gcd (n + 1) (a (n + 2))) from rfl]
    split <;> rename_i he
    · have hodd : a (n + 2) % 2 = 1 := by omega
      have hg := local_odd_of_dvd hodd (Nat.gcd_dvd_right (n + 3) (a (n + 2)))
      constructor <;> omega
    · have hodd : (n + 1) % 2 = 1 := by omega
      have hg := local_odd_of_dvd hodd (Nat.gcd_dvd_left (n + 1) (a (n + 2)))
      constructor <;> omega

private theorem local_a_bound {r : Nat} (hr : 2 ≤ r) : r ≤ a r ∧ a r % 2 = r % 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, r = n + 2 := ⟨r - 2, by omega⟩
  exact local_a_bounds n

private theorem local_d_odd {r : Nat} (hr : 3 ≤ r) : d r % 2 = 1 := by
  have h1 := (local_a_bound (r := r) (by omega)).2
  have h2 := (local_a_bound (r := r - 1) (by omega)).2
  obtain ⟨n, rfl⟩ : ∃ n : Nat, r = n + 2 := ⟨r - 2, by omega⟩
  have hle : a (n + 1) ≤ a (n + 2) := by
    change a (n + 1) ≤ (if (n + 2) % 2 = 0 then a (n + 1) + Nat.gcd (n + 2) (a (n + 1))
        else a (n + 1) + Nat.gcd n (a (n + 1)))
    split <;> omega
  unfold d
  rw [show n + 2 - 1 = n + 1 by omega] at h2 ⊢
  omega

private theorem local_D_even {r : Nat} (hr : 2 ≤ r) : D r % 2 = 0 := by
  obtain ⟨hle, hpar⟩ := local_a_bound hr
  unfold D
  omega

private theorem local_D_update {r : Nat} (hr : 3 ≤ r) : D r + 1 = D (r - 1) + d r := by
  have hprev := (local_a_bound (r := r - 1) (by omega)).1
  have hcurr := (local_a_bound (r := r) (by omega)).1
  obtain ⟨n, rfl⟩ : ∃ n : Nat, r = n + 2 := ⟨r - 2, by omega⟩
  have hle : a (n + 1) ≤ a (n + 2) := by
    change a (n + 1) ≤ (if (n + 2) % 2 = 0 then a (n + 1) + Nat.gcd (n + 2) (a (n + 1))
        else a (n + 1) + Nat.gcd n (a (n + 1)))
    split <;> omega
  unfold D d
  rw [show n + 2 - 1 = n + 1 by omega] at hprev ⊢
  omega
end A166944Research

open A166944Research
namespace A166944Research

theorem _root_.solution {s C r C' : Nat}
    (hstep : IsMovingHorizonStep s C r C') :
    (r % 2 = 0 → C' - r = 2 * d r ∨ 4 * d r ≤ C' - r) ∧
      (r % 2 = 1 → C' - r + 4 = 3 * d r ∨ 5 * d r ≤ C' - r + 4) := by
  constructor
  · intro hr
    have hn : 2 ≤ r := by
      have hs := hstep.1.1
      have hsr := hstep.2.1
      omega
    have hdiv : d r ∣ C' - r := by
      refine Nat.dvd_sub ((a166944_event_dvd_next_horizon hstep).1 hr) ?_
      obtain ⟨j, rfl⟩ : ∃ j : Nat, r = j + 2 := ⟨r - 2, by omega⟩
      rw [local_d_eq, if_pos hr]
      exact Nat.gcd_dvd_left _ _
    have hthree : 3 ≤ r := by
      have hs := hstep.1.1
      have hsr := hstep.2.1
      omega
    obtain ⟨_, _, hle, hpos, _, hD, hD', hinc, hstate⟩ := hstep
    have hdodd := local_d_odd hthree
    have hCev : C' % 2 = 0 := by
      rw [hD']
      exact local_D_even (by omega : 2 ≤ r)
    obtain ⟨k, hk⟩ := hdiv
    have hmod : (C' - r) % 2 = 0 := by omega
    have hkm := congrArg (fun t : Nat => t % 2) hk
    rw [hmod, Nat.mul_mod, hdodd, Nat.one_mul, Nat.mod_mod] at hkm
    have hkpos : 0 < k := by
      by_contra! hh
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.mul_zero] at hk
      omega
    by_cases h2 : k = 2
    · left; rw [hk, h2, Nat.mul_comm]
    · right
      have hk4 : 4 ≤ k := by omega
      rw [hk, Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ hk4
  · intro hr
    have hn : 2 ≤ r := by
      have hs := hstep.1.1
      have hsr := hstep.2.1
      omega
    have hle := hstep.2.2.1
    have hinc := hstep.2.2.2.2.2.2.2.1
    have hdiv : d r ∣ C' - r + 4 := by
      rw [show C' - r + 4 = C' + 2 - (r - 2) by omega]
      refine Nat.dvd_sub ((a166944_event_dvd_next_horizon hstep).2 hr) ?_
      obtain ⟨j, rfl⟩ : ∃ j : Nat, r = j + 2 := ⟨r - 2, by omega⟩
      rw [local_d_eq, if_neg (by omega), Nat.add_sub_cancel]
      exact Nat.gcd_dvd_left _ _
    have hthree : 3 ≤ r := by
      have hs := hstep.1.1
      have hsr := hstep.2.1
      omega
    obtain ⟨_, _, hle, hpos, _, hD, hD', hinc, hstate⟩ := hstep
    have hdodd := local_d_odd hthree
    have hCev : C' % 2 = 0 := by
      rw [hD']
      exact local_D_even (by omega : 2 ≤ r)
    have hsucc := local_D_update hthree
    rw [hD, ← hD'] at hsucc
    obtain ⟨k, hk⟩ := hdiv
    have hmod : (C' - r + 4) % 2 = 1 := by omega
    have hkm := congrArg (fun t : Nat => t % 2) hk
    rw [hmod, Nat.mul_mod, hdodd, Nat.one_mul, Nat.mod_mod] at hkm
    have hk1 : k ≠ 1 := by
      intro hh
      rw [hh, Nat.mul_one] at hk
      omega
    by_cases h3 : k = 3
    · left; rw [hk, h3, Nat.mul_comm]
    · right
      have hk5 : 5 ≤ k := by omega
      rw [hk, Nat.mul_comm 5]
      exact Nat.mul_le_mul_left _ hk5


end A166944Research
