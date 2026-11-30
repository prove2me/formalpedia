-- Prove2me | solution 1 for N4Code.linearWitness_w6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:08.19232+00:00
-- url     : https://prove2.me/submissions/10614572-d908-4c6e-9975-ff78c6ab830a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c1.hex_49.Thm_N4Code_linear_fiber_6
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : a ≤ n3) (hb : b ≤ n5)
    (hc : c ≤ n6) :
    w_i (linearCode n3 n5 n6) 6 (linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c) = c := by
  rw [w_i_eq_card_onesOn]
  unfold onesOn
  rw [linear_fiber_6]
  have hbij : ((Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
      (fun u => n3 + n5 ≤ u.val)).filter
        (fun u => linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c u = true) =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
        (fun u => n3 + n5 ≤ u.val ∧ u.val < n3 + n5 + c) := by
    ext u
    simp [linearWitness]
    intro hA
    constructor
    · intro h
      rcases h with h | h | h
      · omega
      · omega
      · exact h.2
    · intro h
      exact Or.inr (Or.inr ⟨hA, h⟩)
  rw [hbij]
  let f : Fin c → Fin (n3 + n5 + n6) := fun i => ⟨n3 + n5 + i.val, by omega⟩
  have hb2 : (Finset.univ.filter (fun u : Fin (n3 + n5 + n6) =>
      n3 + n5 ≤ u.val ∧ u.val < n3 + n5 + c)) =
      (Finset.univ : Finset (Fin c)).map ⟨f, by
        intro x y hxy
        apply Fin.ext
        have hv := congrArg Fin.val hxy
        simpa [f] using hv⟩ := by
    ext u
    constructor
    · intro hu
      have hu' : n3 + n5 ≤ u.val ∧ u.val < n3 + n5 + c := by simpa using hu
      have hmem : ⟨u.val - (n3 + n5), by omega⟩ ∈ (Finset.univ : Finset (Fin c)) := by simp
      refine Finset.mem_map.mpr ⟨⟨u.val - (n3 + n5), by omega⟩, hmem, ?_⟩
      apply Fin.ext
      change (f ⟨u.val - (n3 + n5), by omega⟩).val = u.val
      simp [f]
      omega
    · intro hm
      rw [Finset.mem_map] at hm
      rcases hm with ⟨i, hi, hiu⟩
      have hv : (f i).val = u.val := congrArg Fin.val hiu
      have hval : n3 + n5 + i.val = u.val := by simpa [f] using hv
      have hge : n3 + n5 ≤ u.val := by omega
      have hlt : u.val < n3 + n5 + c := by omega
      simp [hge, hlt]
  rw [hb2, Finset.card_map]
  simp
end N4Code
