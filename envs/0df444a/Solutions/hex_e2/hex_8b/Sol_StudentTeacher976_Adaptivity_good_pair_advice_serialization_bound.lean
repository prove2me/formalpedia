-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_advice_serialization_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:55:23.42313+00:00
-- url     : https://prove2.me/submissions/5a2baa22-3e5e-4f75-800a-c14c4402e677

import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup

set_option autoImplicit false
open QAdvFew.PoQOracle

private theorem tuple_cons_size (a : List Bool) (l : List (List Bool)) :
    (tup (a :: l)).length = 2 * a.length + 2 + (tup l).length := by
  simp [tup, List.flatMap_cons, Nat.mul_comm, Nat.add_assoc]
  <;> omega

private theorem tuple_size_bound (l : List (List Bool)) (b : ℕ)
    (h : ∀ w ∈ l, w.length ≤ b) :
    (tup l).length ≤ 2 * l.length * (b + 1) := by
  induction l with
  | nil => simp [tup]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
    rw [tuple_cons_size, List.length_cons]
    nlinarith

/-- The four-field advice used in the source's Algorithm 1, with all separators counted. -/
theorem solution (A : List (List (List Bool))) (R : List (List Bool))
    (v : List Bool → List Bool) (n w k : ℕ)
    (hA : ∀ S ∈ A, S.length ≤ k) (hR : R.length ≤ k)
    (hkeys : ∀ x ∈ A.flatten ++ R, x.length ≤ n ∧ (v x).length ≤ w) :
    (tup [List.replicate k true, tup (A.map tup), tup R,
      tup ((A.flatten ++ R).map fun x => tup [x, v x])]).length ≤
      20 * (A.length + 1) * (k + 1) * (n + w + 10) := by
  have hAlen : A.flatten.length ≤ A.length * k := by
    induction A with
    | nil => simp
    | cons S A ih =>
      have hs := hA S List.mem_cons_self
      have ht := ih (fun T hT => hA T (List.mem_cons_of_mem S hT))
        (fun x hx => hkeys x (by
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (List.mem_append_right _ hx)
          · exact List.mem_append_right _ hx))
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      nlinarith
  have hlen : (A.flatten ++ R).length ≤ (A.length + 1) * k := by
    simp only [List.length_append]
    nlinarith
  have hrow : ∀ S ∈ A, (tup S).length ≤ 2 * k * (n + 1) := by
    intro S hS
    have ht := tuple_size_bound S n (fun x hx =>
      (hkeys x (List.mem_append_left _ (List.mem_flatten.mpr ⟨S,hS,hx⟩))).1)
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hA S hS)))
  have hcover := tuple_size_bound (A.map tup) (2 * k * (n + 1)) (by
    intro z hz
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hz
    exact hrow S hS)
  simp only [List.length_map] at hcover
  have hres := tuple_size_bound R n (fun x hx =>
    (hkeys x (List.mem_append_right _ hx)).1)
  have hres' : (tup R).length ≤ 2 * k * (n + 1) :=
    hres.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR))
  have hdict := tuple_size_bound ((A.flatten ++ R).map fun x => tup [x,v x])
    (2 * (n + w + 2)) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hn,hw⟩ := hkeys x hx
      rw [tuple_cons_size,tuple_cons_size]
      change 2 * x.length + 2 + (2 * (v x).length + 2 + 0) ≤ _
      omega)
  simp only [List.length_map] at hdict
  have hdict' : (tup ((A.flatten ++ R).map fun x => tup [x,v x])).length ≤
      2 * ((A.length + 1) * k) * (2 * (n + w + 2) + 1) :=
    hdict.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen))
  rw [tuple_cons_size,tuple_cons_size,tuple_cons_size,tuple_cons_size]
  simp only [List.length_replicate]
  change 2 * k + 2 + (2 * (tup (A.map tup)).length + 2 +
    (2 * (tup R).length + 2 +
    (2 * (tup ((A.flatten ++ R).map fun x => tup [x,v x])).length + 2 + 0))) ≤ _
  calc
    _ ≤ 2*k+2+(2*(2*A.length*(2*k*(n+1)+1))+2+
        (2*(2*k*(n+1))+2+(2*(2*((A.length+1)*k)*(2*(n+w+2)+1))+2+0))) := by
      omega
    _ ≤ _ := by nlinarith
