-- Prove2me | solution 1 for RhoMin.chainM
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T13:16:38.68693+00:00
-- url     : https://prove2.me/submissions/1ab66d6d-be60-48c7-bad8-f59154865643

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_0e.hex_46.Thm_RhoMin_pass
import Theorems.hex_29.hex_4f.Thm_RhoMin_endp
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

variable {A : V → V → Prop}

theorem cnt_append (S : Finset V) (l₁ l₂ : List V) : cnt S (l₁ ++ l₂) = cnt S l₁ + cnt S l₂ := by
  simp [cnt, List.countP_append]

theorem cnt_cons (S : Finset V) (x : V) (l : List V) :
    cnt S (x :: l) = cnt S l + if x ∈ S then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem cnt_le_one_of_subsingleton {S : Finset V} {l : List V} (hnd : l.Nodup) (x : V)
    (h : ∀ y ∈ l, y ∈ S → y = x) : cnt S l ≤ 1 := by
  have : cnt S l = (l.filter (fun y => decide (y ∈ S))).length := by
    simp [cnt, List.countP_eq_length_filter]
  rw [this]
  have hnd' : (l.filter (fun y => decide (y ∈ S))).Nodup := hnd.filter _
  have hsub : ∀ y ∈ l.filter (fun y => decide (y ∈ S)), y = x := by
    intro y hy; simp only [List.mem_filter, decide_eq_true_eq] at hy; exact h y hy.1 hy.2
  rcases hf : l.filter (fun y => decide (y ∈ S)) with _ | ⟨u, _ | ⟨v, r⟩⟩
  · simp
  · simp
  · exfalso
    rw [hf] at hnd' hsub
    have hu := hsub u (by simp)
    have hv := hsub v (by simp)
    exact (List.nodup_cons.1 hnd').1 (by simp [hu, hv])
end RhoMin

namespace RhoMin

variable {A : ℕ → ℕ → Prop} {C : ChainData}

/-- The ends of a list (first, last). -/
def ends (Q : List ℕ) : List ℕ := Q.head?.toList ++ Q.getLast?.toList

theorem isEnd_iff_mem_ends {x : ℕ} {Q : List ℕ} : IsEnd x Q ↔ x ∈ ends Q := by
  simp [IsEnd, ends]

/-- Covering: every vertex of the chain is z₀, in some `M j`, or some `z (j+1)`. -/
theorem length_le_sum (hC : IsChain A C) :
    ∀ Q : List ℕ, (∀ x ∈ Q, x ∈ C.X) →
      Q.length ≤ cnt {C.z 0} Q + ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q)
  | [], _ => by simp
  | x :: Q, hX => by
    have ih := length_le_sum hC Q (fun y hy => hX y (by simp [hy]))
    have hx : 1 ≤ (if x ∈ ({C.z 0} : Finset ℕ) then 1 else 0) + ∑ j ∈ Finset.range C.K,
        ((if x ∈ C.M j then 1 else 0) + (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) := by
      rcases hC.cover x (hX x (by simp)) with h | ⟨j, hj, h⟩
      · simp [h]
      · have : 1 ≤ (if x ∈ C.M j then 1 else 0) + (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0) := by
          rcases h with h | h <;> simp [h]
        have h2 := Finset.single_le_sum (f := fun j => (if x ∈ C.M j then 1 else 0) +
          (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hj)
        omega
    simp only [cnt_cons, List.length_cons]
    rw [show (∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + (if x ∈ C.M j then 1 else 0) +
        (cnt {C.z (j + 1)} Q + if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0))) =
        ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q) +
        ∑ j ∈ Finset.range C.K, ((if x ∈ C.M j then 1 else 0) +
          (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; omega]
    omega

/-- Each vertex lies in at most one `M j`. -/
theorem sum_ind_le_one (hC : IsChain A C) (x : ℕ) :
    ∑ j ∈ Finset.range C.K, (if x ∈ C.M j then 1 else 0) ≤ 1 := by
  suffices h : ∀ k ≤ C.K, ∑ j ∈ Finset.range k, (if x ∈ C.M j then 1 else 0) ≤ 1 from h _ le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    by_cases hxk : x ∈ C.M k
    · have h0 : ∑ j ∈ Finset.range k, (if x ∈ C.M j then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.1 hj
        simp [hC.Mdisj k (by omega) j (by omega) (by omega) x hxk]
      rw [h0]; simp [hxk]
    · simp only [hxk, ite_false, Nat.add_zero]; exact ih (by omega)

theorem sum_cnt_le_length (hC : IsChain A C) :
    ∀ l : List ℕ, ∑ j ∈ Finset.range C.K, cnt (C.M j) l ≤ l.length
  | [] => by simp [cnt]
  | x :: l => by
    have ih := sum_cnt_le_length hC l
    have h1 := sum_ind_le_one hC x
    simp only [cnt_cons, Finset.sum_add_distrib, List.length_cons]
    omega

theorem sum_cnt_zero_of_out (hC : IsChain A C) {x : ℕ} (hx : ∀ j < C.K, x ∉ C.M j) :
    ∑ j ∈ Finset.range C.K, cnt (C.M j) [x] = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [cnt, hx j (Finset.mem_range.1 hj)]

theorem cnt_single_le_one {Q : List ℕ} (hnd : Q.Nodup) (y : ℕ) : cnt {y} Q ≤ 1 :=
  cnt_le_one_of_subsingleton hnd y (fun x _ hx => by simpa using hx)

theorem I_sub_M (j : ℕ) {x : ℕ} (h : x ∈ C.I j) : x ∈ C.M j := by
  unfold ChainData.M; simp [h]

/-- A path with an end outside every `M j` has at most one end in the pieces. -/
theorem sum_ends_le_one (hC : IsChain A C) {Q : List ℕ} {z : ℕ} (hz : ∀ j < C.K, z ∉ C.M j)
    (hzQ : IsEnd z Q) : ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) ≤ 1 := by
  have hsplit : ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) =
      ∑ j ∈ Finset.range C.K, cnt (C.M j) Q.head?.toList +
      ∑ j ∈ Finset.range C.K, cnt (C.M j) Q.getLast?.toList := by
    simp only [ends, cnt_append, Finset.sum_add_distrib]
  have hlen : ∀ o : Option ℕ, o.toList.length ≤ 1 := fun o => by cases o <;> simp
  rcases hzQ with h | h
  · rw [hsplit, h]
    have h1 : ∑ j ∈ Finset.range C.K, cnt (C.M j) (some z).toList = 0 := sum_cnt_zero_of_out hC hz
    have h2 := (sum_cnt_le_length hC Q.getLast?.toList).trans (hlen _)
    omega
  · rw [hsplit, h]
    have h1 : ∑ j ∈ Finset.range C.K, cnt (C.M j) (some z).toList = 0 := sum_cnt_zero_of_out hC hz
    have h2 := (sum_cnt_le_length hC Q.head?.toList).trans (hlen _)
    omega

/-- A path with an end outside every `I j` does not have both ends in one interior. -/
theorem not_both_of_end {Q : List ℕ} {z : ℕ} (hz : ∀ j < C.K, z ∉ C.M j) (hzQ : IsEnd z Q) :
    ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)) := by
  rintro j hj ⟨⟨x, hx, hxI⟩, ⟨y, hy, hyI⟩⟩
  rcases hzQ with h | h
  · rw [Option.mem_def, h] at hx; cases hx; exact hz j hj (I_sub_M j hxI)
  · rw [Option.mem_def, h] at hy; cases hy; exact hz j hj (I_sub_M j hyI)

theorem sum_piece2 (K L : ℕ) (e f : ℕ → ℕ) :
    ∑ j ∈ Finset.range K, (2 + (L + 3) * (e j + f j)) =
      2 * K + (L + 3) * ∑ j ∈ Finset.range K, e j + (L + 3) * ∑ j ∈ Finset.range K, f j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Nat.mul_add (L + 3) (e K), Nat.mul_add (L + 3) _ (e K), Nat.mul_add (L + 3) _ (f K)]
    omega
end RhoMin

open RhoMin
variable {A : ℕ → ℕ → Prop} {C : ChainData}

theorem solution (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L) :
    BoundM A C.X (C.z 0) (C.z C.K) (2 * C.K + 2 * L + 7) := by
  intro D₁ D₂ hnd1 hnd2 hw1 hw2 hX1 hX2 hdisj he1 he2
  have hz1 : ∀ j < C.K, C.z 0 ∉ C.M j := fun j hj => hC.zM 0 (Nat.zero_le _) j hj
  have hz2 : ∀ j < C.K, C.z C.K ∉ C.M j := fun j hj => hC.zM C.K le_rfl j hj
  have hndD : (D₁ ++ D₂).Nodup :=
    List.nodup_append.2 ⟨hnd1, hnd2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hXD : ∀ x ∈ D₁ ++ D₂, x ∈ C.X := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hX1 x h
    · exact hX2 x h
  have hpiece : ∀ j ∈ Finset.range C.K, cnt (C.M j) (D₁ ++ D₂) + cnt {C.z (j + 1)} (D₁ ++ D₂) ≤
      2 + (L + 3) * (cnt (C.M j) (ends D₁) + cnt (C.M j) (ends D₂)) := by
    intro j hjr
    have hj := Finset.mem_range.1 hjr
    have hz := cnt_single_le_one hndD (C.z (j + 1))
    rw [cnt_append]
    have out_of : ∀ Q : List ℕ, cnt (C.M j) (ends Q) = 0 → ∀ x, IsEnd x Q → x ∉ C.M j := by
      intro Q h x hx hxM
      rw [isEnd_iff_mem_ends] at hx
      simp only [cnt, List.countP_eq_zero, decide_eq_true_eq] at h
      exact h x hx hxM
    have b1 : cnt (C.M j) D₁ ≤ if cnt (C.M j) (ends D₁) = 0 then 1 else L + 3 := by
      split_ifs with h
      · exact (pass hC hj hnd1 hw1 hX1 (out_of D₁ h)).1
      · exact (endp hC hj (hL j hj) hnd1 hw1 hX1 (not_both_of_end hz1 he1 j hj)).2
    have b2 : cnt (C.M j) D₂ ≤ if cnt (C.M j) (ends D₂) = 0 then 1 else L + 3 := by
      split_ifs with h
      · exact (pass hC hj hnd2 hw2 hX2 (out_of D₂ h)).1
      · exact (endp hC hj (hL j hj) hnd2 hw2 hX2 (not_both_of_end hz2 he2 j hj)).2
    have both : cnt (C.M j) (ends D₁) = 0 → cnt (C.M j) (ends D₂) = 0 →
        cnt (C.M j) D₁ + cnt (C.M j) D₂ ≤ 1 := by
      intro h1 h2
      have p1 := pass hC hj hnd1 hw1 hX1 (out_of D₁ h1)
      have p2 := pass hC hj hnd2 hw2 hX2 (out_of D₂ h2)
      by_contra hc
      have h3 : cnt (C.M j) D₁ ≠ 0 := by omega
      have h4 : cnt (C.M j) D₂ ≠ 0 := by omega
      exact hdisj _ (p1.2 h3).1 (p2.2 h4).1
    have m1 : cnt (C.M j) (ends D₁) ≠ 0 → L + 3 ≤ (L + 3) * cnt (C.M j) (ends D₁) :=
      fun h => Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    have m2 : cnt (C.M j) (ends D₂) ≠ 0 → L + 3 ≤ (L + 3) * cnt (C.M j) (ends D₂) :=
      fun h => Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    rw [Nat.mul_add]
    split_ifs at b1 b2 <;> omega
  have h1 := length_le_sum hC (D₁ ++ D₂) hXD
  have h2 := Finset.sum_le_sum hpiece
  rw [sum_piece2] at h2
  have h3 := cnt_single_le_one hndD (C.z 0)
  have s1 := Nat.mul_le_mul_left (L + 3) (sum_ends_le_one hC hz1 he1)
  have s2 := Nat.mul_le_mul_left (L + 3) (sum_ends_le_one hC hz2 he2)
  simp only [List.length_append] at h1
  omega
