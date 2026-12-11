-- Prove2me | solution 1 for QuantumWassersteinQEC.telescoping_odd_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:48:15.694686+00:00
-- url     : https://prove2.me/submissions/12c5db2d-d911-4782-9084-9d35af1a5131

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (t : Nat) (q a : Nat → Int)
    (h_qa : ∀ r, r < t → q r ≤ a r)
    (h_aq : ∀ r, r < t → a r ≤ q (r + 1))
    (hq0 : 0 ≤ q 0) :
    let sumQ := (List.range t).foldl (fun acc r => acc + q r) 0;
    let sumA := (List.range t).foldl (fun acc r => acc + a r) 0;
    -q t ≤ 2 * (sumQ - sumA) + q t ∧ 2 * (sumQ - sumA) + q t ≤ q t := by
  have h_upper : ∀ k, k ≤ t →
      (List.range k).foldl (fun acc r => acc + q r) 0 ≤
      (List.range k).foldl (fun acc r => acc + a r) 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ t := Nat.le_of_succ_le hk
      have hlt : k < t := hk
      have h1 := ih hk'
      have h2 := h_qa k hlt
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega
  have h_lower : ∀ k, k ≤ t →
      (List.range k).foldl (fun acc r => acc + a r) 0 -
      (List.range k).foldl (fun acc r => acc + q r) 0 ≤ q k - q 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ t := Nat.le_of_succ_le hk
      have hlt : k < t := hk
      have h1 := ih hk'
      have h2 := h_aq k hlt
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega
  have hu := h_upper t (Nat.le_refl t)
  have hl := h_lower t (Nat.le_refl t)
  dsimp only
  omega
