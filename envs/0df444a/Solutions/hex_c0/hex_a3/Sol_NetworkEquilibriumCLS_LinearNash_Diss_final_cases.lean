-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.final_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:10:54.640068+00:00
-- url     : https://prove2.me/submissions/92d99936-cf42-44ac-9298-ac08e978161a

import Theorems.hex_e1.hex_b5.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_3
import Theorems.hex_db.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_6_8
import Theorems.hex_a4.hex_18.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_9_15
import Theorems.hex_c0.hex_ed.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_16_19
import Theorems.hex_7b.hex_55.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_8
import Theorems.hex_19.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_9
import Theorems.hex_92.hex_83.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_10
import Theorems.hex_1b.hex_31.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_14
import Theorems.hex_e8.hex_14.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_15
import Theorems.hex_e1.hex_c6.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_none
import Theorems.hex_f3.hex_04.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lookW_bound
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL3

def sg (c : ℕ → Bool) (u v : ℕ) : ℤ := if c u = c v then 1 else -1

def nt (c : ℕ → Bool) (v : ℕ) (e : ℕ × ℕ × ℕ) : ℤ :=
  if e.1 = v then (e.2.2 : ℤ) * sg c e.2.1 v
  else if e.2.1 = v then (e.2.2 : ℤ) * sg c e.1 v else 0

def NT (c : ℕ → Bool) (v : ℕ) (L : List (ℕ × ℕ × ℕ)) : ℤ := (L.map (nt c v)).sum

theorem NT_nil (c : ℕ → Bool) (v : ℕ) : NT c v [] = 0 := rfl

theorem NT_cons (c : ℕ → Bool) (v : ℕ) (e : ℕ × ℕ × ℕ) (L : List (ℕ × ℕ × ℕ)) :
    NT c v (e :: L) = nt c v e + NT c v L := by
  simp [NT]

theorem NT_append (c : ℕ → Bool) (v : ℕ) (L1 L2 : List (ℕ × ℕ × ℕ)) :
    NT c v (L1 ++ L2) = NT c v L1 + NT c v L2 := by
  simp [NT]

theorem NT_flatMap {α : Type} (c : ℕ → Bool) (v : ℕ) (l : List α) (f : α → List (ℕ × ℕ × ℕ)) :
    NT c v (l.flatMap f) = (l.map (fun a => NT c v (f a))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, NT_append, ih]

theorem NT_scaleE (c : ℕ → Bool) (v s : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    NT c v (scaleE s L) = (s : ℤ) * NT c v L := by
  induction L with
  | nil => simp [NT, scaleE]
  | cons e L ih =>
    have : scaleE s (e :: L) = (e.1, e.2.1, s * e.2.2) :: scaleE s L := rfl
    rw [this, NT_cons, NT_cons, ih, mul_add]
    congr 1
    unfold nt
    split_ifs <;> push_cast <;> ring

theorem nt_abs (c : ℕ → Bool) (v : ℕ) (e : ℕ × ℕ × ℕ) : -(e.2.2 : ℤ) ≤ nt c v e ∧ nt c v e ≤ e.2.2 := by
  unfold nt sg
  split_ifs <;> constructor <;> linarith [(Nat.cast_nonneg e.2.2 : (0:ℤ) ≤ e.2.2)]

theorem NT_abs (c : ℕ → Bool) (v : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    -(relTot L : ℤ) ≤ NT c v L ∧ NT c v L ≤ relTot L := by
  induction L with
  | nil => simp [NT, relTot]
  | cons e L ih =>
    have h1 : (relTot (e :: L) : ℤ) = e.2.2 + relTot L := by simp [relTot]
    rw [NT_cons, h1]
    have := nt_abs c v e
    constructor <;> linarith [ih.1, ih.2, this.1, this.2]

theorem NT_zero (c : ℕ → Bool) (v : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : ∀ e ∈ L, e.1 ≠ v ∧ e.2.1 ≠ v) :
    NT c v L = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [NT_cons, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have := h e (by simp)
    simp [nt, this.1, this.2]

theorem NT_zero' (c : ℕ → Bool) (v : ℕ) (L : List (ℕ × ℕ × ℕ)) (S : List ℕ)
    (h : ∀ e ∈ L, e.1 ∈ S ∧ e.2.1 ∈ S) (hv : v ∉ S) : NT c v L = 0 :=
  NT_zero c v L (fun e he => ⟨fun h1 => hv (h1 ▸ (h e he).1), fun h1 => hv (h1 ▸ (h e he).2)⟩)

def cnb (v : ℕ) (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.filterMap (fun e => if e.1 = v then some (e.2.1, e.2.2) else if e.2.1 = v then some (e.1, e.2.2) else none)

theorem cnb_NT (c : ℕ → Bool) (v : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    (((((cnb v L).filter (fun e => c e.1 == c v)).map (fun e => e.2)).sum : ℕ) : ℤ) -
      (((((cnb v L).filter (fun e => c e.1 != c v)).map (fun e => e.2)).sum : ℕ) : ℤ) = NT c v L := by
  induction L with
  | nil => simp [cnb, NT]
  | cons e L ih =>
    rw [NT_cons, ← ih]
    unfold cnb
    rw [List.filterMap_cons]
    unfold nt sg
    by_cases h1 : e.1 = v
    · simp only [h1, if_true]
      by_cases h2 : c e.2.1 = c v
      · simp [h2]; ring
      · simp [h2]; ring
    · by_cases h3 : e.2.1 = v
      · simp only [h1, h3, if_true, if_false]
        by_cases h2 : c e.1 = c v
        · simp [h2]; ring
        · simp [h2]; ring
      · simp only [h1, h3, if_false]
        simp

def bDis (c : ℕ → Bool) (v : ℕ) (B : List (Bool × ℕ)) : ℤ :=
  ((((B.filter (fun t => t.1 != c v)).map (fun t => t.2)).sum : ℕ) : ℤ) -
    ((((B.filter (fun t => t.1 == c v)).map (fun t => t.2)).sum : ℕ) : ℤ)

theorem robust (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (v : ℕ) (h2 : 2 ≤ v)
    (hv : v < nV D) : NT c v (dissNet D).E + bDis c v ((dissNet D).biasNbr c v) ≤ (dissNet D).lookW v := by
  have h := hc.2 v h2 hv
  have e := cnb_NT c v (dissNet D).E
  unfold bDis
  have : (dissNet D).coreNbr v = cnb v (dissNet D).E := rfl
  rw [this] at h
  have h' : ((((cnb v (dissNet D).E).filter (fun e => c e.1 == c v)).map (fun e => e.2)).sum : ℕ) +
      ((((dissNet D).biasNbr c v).filter (fun t => t.1 != c v)).map (fun t => t.2)).sum ≤
    ((((cnb v (dissNet D).E).filter (fun e => c e.1 != c v)).map (fun e => e.2)).sum : ℕ) +
      ((((dissNet D).biasNbr c v).filter (fun t => t.1 == c v)).map (fun t => t.2)).sum + (dissNet D).lookW v := h
  have h'' := (Nat.cast_le (α := ℤ)).mpr h'
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at h''
  linarith

theorem bDis_nil (c : ℕ → Bool) (v : ℕ) : bDis c v [] = 0 := by simp [bDis]

theorem bDis_single (c : ℕ → Bool) (v : ℕ) (t : Bool) (w : ℕ) :
    bDis c v [(t, w)] = if t = c v then -(w : ℤ) else (w : ℤ) := by
  unfold bDis
  by_cases h : t = c v <;> simp [h]

theorem NT_E (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    NT c v (dissNet D).E = (s2 D : ℤ) * NT c v e2 + (s34 D : ℤ) * NT c v (e34 D) + (s5 D : ℤ) * NT c v (e5 D) +
      (s6 D : ℤ) * NT c v (e6 D) + (s7 D : ℤ) * NT c v (e7 D) := by
  simp only [dissNet, NT_append, NT_scaleE]

theorem NT_e34 (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    NT c v (e34 D) = NT c v (e4b D 0) + ((List.range D.N).map (fun t => NT c v (e3 D 0 (t + 1)) + NT c v (e4 D 0 (t + 1)))).sum +
      (NT c v (e4b D 1) + ((List.range D.N).map (fun t => NT c v (e3 D 1 (t + 1)) + NT c v (e4 D 1 (t + 1)))).sum) := by
  unfold e34
  simp only [NT_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NT_append, add_zero]

theorem NT_e5 (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    NT c v (e5 D) = NT c v [(vd 0, 0, 1), (vd 0, 0, 1), (vd 1, 1, 1), (vd 1, 1, 1)] +
      (((List.range D.m).map (fun t => NT c v
        [(vg D 0 (t+1) 0, 1, 4 ^ (t+1)), (vg D 0 (t+1) 0, vu D 0 (t+1) 13, 4 ^ (t+1)), (vu D 0 (t+1) 13, vu D 0 (t+1) 14, 4 ^ (t+1)),
     (vu D 0 (t+1) 14, vd 0, 4 ^ (t+1)), (vg D 0 (D.m + (t+1)) 0, 0, 4 ^ (t+1)), (vg D 0 (D.m + (t+1)) 0, vu D 0 (t+1) 15, 4 ^ (t+1)),
     (vu D 0 (t+1) 15, vu D 0 (t+1) 16, 4 ^ (t+1)), (vu D 0 (t+1) 16, vd (1 - 0), 4 ^ (t+1))])).sum +
      ((List.range D.m).map (fun t => NT c v
        [(vg D 1 (t+1) 0, 1, 4 ^ (t+1)), (vg D 1 (t+1) 0, vu D 1 (t+1) 13, 4 ^ (t+1)), (vu D 1 (t+1) 13, vu D 1 (t+1) 14, 4 ^ (t+1)),
     (vu D 1 (t+1) 14, vd 1, 4 ^ (t+1)), (vg D 1 (D.m + (t+1)) 0, 0, 4 ^ (t+1)), (vg D 1 (D.m + (t+1)) 0, vu D 1 (t+1) 15, 4 ^ (t+1)),
     (vu D 1 (t+1) 15, vu D 1 (t+1) 16, 4 ^ (t+1)), (vu D 1 (t+1) 16, vd (1 - 1), 4 ^ (t+1))])).sum) := by
  unfold e5
  simp only [NT_append, NT_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem lsum_zero (N : ℕ) (f : ℕ → ℤ) (h : ∀ t < N, f t = 0) : ((List.range N).map f).sum = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun t ht => h t (by omega)), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h N (by omega)]
    simp

theorem lsum_single (N a : ℕ) (f : ℕ → ℤ) (ha : a < N) (h : ∀ t < N, t ≠ a → f t = 0) :
    ((List.range N).map f).sum = f a := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases haN : a = N
    · subst haN
      rw [lsum_zero a f (fun t ht => h t (by omega) (by omega))]
      simp
    · rw [ih (by omega) (fun t ht hta => h t (by omega) hta), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h N (by omega) (Ne.symm haN)]
      simp

theorem lsum_two (N a b : ℕ) (f : ℕ → ℤ) (hab : a < b) (hb : b < N) (h : ∀ t < N, t ≠ a → t ≠ b → f t = 0) :
    ((List.range N).map f).sum = f a + f b := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hbN : b = N
    · subst hbN
      rw [lsum_single b a f hab (fun t ht hta => h t (by omega) hta (by omega))]
      simp
    · rw [ih (by omega) (fun t ht hta htb => h t (by omega) hta htb), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h N (by omega) (by omega) (Ne.symm hbN)]
      simp

theorem lsum_nonneg (N : ℕ) (f : ℕ → ℤ) (h : ∀ t < N, 0 ≤ f t) : 0 ≤ ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ih (fun t ht => h t (by omega))
    have := h N (by omega)
    simp; linarith

theorem vref_rng (D : NorCkt) (hW : D.WF) (κ j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ D.N) :
    (base D κ ≤ vref D κ (D.inp j).1 ∧ vref D κ (D.inp j).1 < base D κ + D.n + 29 * D.N) ∧
    (base D κ ≤ vref D κ (D.inp j).2 ∧ vref D κ (D.inp j).2 < base D κ + D.n + 29 * D.N) := by
  obtain ⟨h1, h2, h3⟩ := hW
  by_cases hj' : j ≤ D.N - D.n
  · obtain ⟨a1, a2, a3, a4⟩ := h2 j hj hj'
    unfold vref
    rw [if_pos a2, if_pos a4]
    unfold vg
    omega
  · have hk := h3 (j - (D.N - D.n)) (by omega) (by omega)
    have e : D.N - D.n + (j - (D.N - D.n)) = j := by omega
    rw [e] at hk
    rw [hk]
    unfold vref
    simp only
    rw [if_neg (by omega)]
    unfold vx
    omega

theorem e2_zero (c : ℕ → Bool) (v : ℕ) (hv : 6 ≤ v) : NT c v e2 = 0 := by
  apply NT_zero
  unfold e2
  simp only [List.forall_mem_cons, vd, vU]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem e4b_zero (D : NorCkt) (c : ℕ → Bool) (κ v : ℕ) (hκ : κ < 2) (hv : 4 ≤ v)
    (hr : v < base D κ + D.n + 29 * D.N + 4 * D.m ∨ base D κ + D.n + 33 * D.N + 4 * D.m + 4 ≤ v) :
    NT c v (e4b D κ) = 0 := by
  apply NT_zero
  unfold e4b
  simp only [List.forall_mem_cons, vd, vy, vz]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem e4_zero (D : NorCkt) (c : ℕ → Bool) (κ j v : ℕ) (hj : 1 ≤ j) (hjN : j ≤ D.N) (hv : 2 ≤ v)
    (hr : v < base D κ + D.n + 29 * D.N + 4 * D.m ∨ base D κ + D.n + 33 * D.N + 4 * D.m + 4 ≤ v)
    (h6 : v ≠ vg D κ j 6) (h7 : v ≠ vg D κ j 7) (h8 : v ≠ vg D κ j 8) :
    NT c v (e4 D κ j) = 0 := by
  apply NT_zero
  unfold e4
  simp only [List.forall_mem_cons, vy, vz]
  repeat' constructor
  all_goals first | exact Ne.symm h6 | exact Ne.symm h7 | exact Ne.symm h8 | omega | (intro x hx; simp at hx)

theorem e3_zero (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ j v : ℕ) (hj : 1 ≤ j) (hjN : j ≤ D.N) (hv : 2 ≤ v)
    (hr : v < base D κ ∨ base D κ + D.n + 29 * D.N ≤ v) : NT c v (e3 D κ j) = 0 := by
  have hR := vref_rng D hW κ j hj hjN
  have hI1 : vref D κ (D.inp j).1 ≠ v := by omega
  have hI2 : vref D κ (D.inp j).2 ≠ v := by omega
  apply NT_zero
  unfold e3
  simp only [List.forall_mem_map, List.forall_mem_cons]
  repeat' constructor
  all_goals first | exact hI1 | exact hI2 | (simp only [vg]; omega) | omega | (intro x hx; simp at hx)

theorem lsum_congr (N : ℕ) (f g : ℕ → ℤ) (h : ∀ t < N, f t = g t) :
    ((List.range N).map f).sum = ((List.range N).map g).sum := by
  congr 1
  apply List.map_congr_left
  intro t ht
  exact h t (List.mem_range.mp ht)

def e5k (D : NorCkt) (κ t : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(vg D κ (t+1) 0, 1, 4 ^ (t+1)), (vg D κ (t+1) 0, vu D κ (t+1) 13, 4 ^ (t+1)), (vu D κ (t+1) 13, vu D κ (t+1) 14, 4 ^ (t+1)),
     (vu D κ (t+1) 14, vd κ, 4 ^ (t+1)), (vg D κ (D.m + (t+1)) 0, 0, 4 ^ (t+1)), (vg D κ (D.m + (t+1)) 0, vu D κ (t+1) 15, 4 ^ (t+1)),
     (vu D κ (t+1) 15, vu D κ (t+1) 16, 4 ^ (t+1)), (vu D κ (t+1) 16, vd (1 - κ), 4 ^ (t+1))]

theorem NT_e5' (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    NT c v (e5 D) = NT c v [(vd 0, 0, 1), (vd 0, 0, 1), (vd 1, 1, 1), (vd 1, 1, 1)] +
      (((List.range D.m).map (fun t => NT c v (e5k D 0 t))).sum +
      ((List.range D.m).map (fun t => NT c v (e5k D 1 t))).sum) := by
  rw [NT_e5]
  rfl

theorem e5c_zero (c : ℕ → Bool) (v : ℕ) (hv : 4 ≤ v) :
    NT c v [(vd 0, 0, 1), (vd 0, 0, 1), (vd 1, 1, 1), (vd 1, 1, 1)] = 0 := by
  apply NT_zero
  simp only [List.forall_mem_cons, vd]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

def inG (D : NorCkt) (κ v : ℕ) : Prop := base D κ + D.n ≤ v ∧ v < base D κ + D.n + 29 * D.N
def inU (D : NorCkt) (κ v : ℕ) : Prop := base D κ + D.n + 29 * D.N ≤ v ∧ v < base D κ + D.n + 29 * D.N + 4 * D.m
def inV7 (D : NorCkt) (κ v : ℕ) : Prop :=
  base D κ + D.n + 33 * D.N + 4 * D.m + 4 ≤ v ∧ v < base D κ + 6 * D.n + 33 * D.N + 4 * D.m + 4

theorem e5k_zero (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ t v : ℕ) (hκ : κ < 2) (ht : t < D.m) (hv : 4 ≤ v)
    (h1 : v ≠ vg D κ (t + 1) 0) (h2 : v ≠ vg D κ (D.m + (t + 1)) 0) (hU : ¬ inU D κ v) :
    NT c v (e5k D κ t) = 0 := by
  unfold inU at hU
  have hN := hW.1
  apply NT_zero
  unfold e5k
  simp only [List.forall_mem_cons, vd, vu]
  repeat' constructor
  all_goals first | exact Ne.symm h1 | exact Ne.symm h2 | omega | (intro x hx; simp at hx)

theorem e6_zero (D : NorCkt) (c : ℕ → Bool) (v : ℕ) (hv : 4 ≤ v) (h0 : ¬ inV7 D 0 v) (h1 : ¬ inV7 D 1 v) :
    NT c v (e6 D) = 0 := by
  unfold inV7 at h0 h1
  apply NT_zero
  intro e he
  unfold e6 at he
  simp only [List.mem_flatMap, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at he
  obtain ⟨κ, hκ, t, ht, he⟩ := he
  rcases hκ with rfl | rfl <;> rcases he with rfl | rfl <;> simp only [vd, v7] <;> omega

theorem e7_zero (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (v : ℕ) (hv : 4 ≤ v) (h0 : ¬ inV7 D 0 v) (h1 : ¬ inV7 D 1 v)
    (g0 : ¬ inG D 0 v) (g1 : ¬ inG D 1 v) : NT c v (e7 D) = 0 := by
  unfold inV7 at h0 h1
  unfold inG at g0 g1
  have hN := hW.1
  apply NT_zero
  intro e he
  unfold e7 at he
  simp only [List.mem_flatMap, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at he
  obtain ⟨κ, hκ, t, ht, he⟩ := he
  rcases hκ with rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [vd, v7, vg, Nat.sub_zero, Nat.sub_self] <;> omega

theorem NT_YZ (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ v : ℕ) (hκ : κ < 2)
    (hv1 : base D κ + D.n + 29 * D.N + 4 * D.m ≤ v) (hv2 : v < base D κ + D.n + 33 * D.N + 4 * D.m + 4) :
    NT c v (dissNet D).E = (s34 D : ℤ) * (NT c v (e4b D κ) +
      ((List.range D.N).map (fun t => NT c v (e4 D κ (t + 1)))).sum) := by
  have hN := hW.1
  have hb : base D 1 = base D 0 + blkSize D := by simp [base]
  have hb0 : base D 0 = 6 := by simp [base]
  have hbs : blkSize D = 6 * D.n + 33 * D.N + 4 * D.m + 4 := rfl
  rw [NT_E, NT_e34, NT_e5', e2_zero c v (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega),
    e5c_zero c v (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)]
  have hz5 : ∀ κ' < 2, ((List.range D.m).map (fun t => NT c v (e5k D κ' t))).sum = 0 := by
    intro κ' hκ'
    apply lsum_zero
    intro t ht
    apply e5k_zero D hW c κ' t v hκ' ht (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    · rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
        simp only [vg] <;> omega
    · rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
        simp only [vg] <;> omega
    · unfold inU
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  rw [hz5 0 (by norm_num), hz5 1 (by norm_num)]
  rw [e6_zero D c v (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    (by unfold inV7; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    (by unfold inV7; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)]
  rw [e7_zero D hW c v (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    (by unfold inV7; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    (by unfold inV7; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    (by unfold inG; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    (by unfold inG; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)]
  have h3 : ∀ κ' < 2, ∀ t < D.N, NT c v (e3 D κ' (t + 1)) = 0 := by
    intro κ' hκ' t ht
    apply e3_zero D hW c κ' (t + 1) v (by omega) (by omega)
      (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  have h4 : ∀ t < D.N, NT c v (e4 D (1 - κ) (t + 1)) = 0 := by
    intro t ht
    apply e4_zero D c (1 - κ) (t + 1) v (by omega) (by omega)
      (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    · rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp only [Nat.sub_zero, Nat.sub_self] <;> omega
    all_goals rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp only [vg, Nat.sub_zero, Nat.sub_self] <;> omega
  have h4b : NT c v (e4b D (1 - κ)) = 0 := by
    apply e4b_zero D c (1 - κ) v (by omega) (by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega)
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp only [Nat.sub_zero, Nat.sub_self] <;> omega
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · simp only [Nat.sub_zero, Nat.sub_self] at h4 h4b
    rw [lsum_congr D.N (fun t => NT c v (e3 D 0 (t + 1)) + NT c v (e4 D 0 (t + 1))) (fun t => NT c v (e4 D 0 (t + 1)))
        (fun t ht => by rw [h3 0 (by norm_num) t ht]; ring),
      lsum_congr D.N (fun t => NT c v (e3 D 1 (t + 1)) + NT c v (e4 D 1 (t + 1))) (fun _ => 0)
        (fun t ht => by rw [h3 1 (by norm_num) t ht, h4 t ht]; ring), lsum_zero D.N _ (fun _ _ => rfl), h4b]
    ring
  · simp only [Nat.sub_zero, Nat.sub_self] at h4 h4b
    rw [lsum_congr D.N (fun t => NT c v (e3 D 1 (t + 1)) + NT c v (e4 D 1 (t + 1))) (fun t => NT c v (e4 D 1 (t + 1)))
        (fun t ht => by rw [h3 1 (by norm_num) t ht]; ring),
      lsum_congr D.N (fun t => NT c v (e3 D 0 (t + 1)) + NT c v (e4 D 0 (t + 1))) (fun _ => 0)
        (fun t ht => by rw [h3 0 (by norm_num) t ht, h4 t ht]; ring), lsum_zero D.N _ (fun _ _ => rfl), h4b]
    ring

end KL3

namespace KL3

theorem e4_at_z2i (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vz D κ (2 * i)) (e4 D κ i) =
      (2:ℤ) ^ (12 * i - 2) * sg c (vg D κ i 7) (vz D κ (2 * i)) +
      ((2:ℤ) ^ (12 * i - 2) + 2 ^ (4 * i + 2)) * sg c 1 (vz D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 2) * sg c (vy D κ (2 * i - 1)) (vz D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 3) * sg c (vy D κ (2 * i)) (vz D κ (2 * i)) := by
  simp only [NT, e4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vg]; omega)) only [if_neg, if_true]
  push_cast
  ring

theorem e4_at_y2i (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vy D κ (2 * i)) (e4 D κ i) =
      (2:ℤ) ^ (12 * i) * sg c (vg D κ i 8) (vy D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 4) * sg c (vz D κ (2 * i + 1)) (vy D κ (2 * i)) +
      ((2:ℤ) ^ (12 * i) + 2 ^ (4 * i + 3)) * sg c 0 (vy D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 3) * sg c (vz D κ (2 * i)) (vy D κ (2 * i)) := by
  simp only [NT, e4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vg]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4_at_z2i1 (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vz D κ (2 * i + 1)) (e4 D κ i) =
      (2:ℤ) ^ (12 * i + 6) * sg c (vg D κ i 6) (vz D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 5) * sg c (vy D κ (2 * i + 1)) (vz D κ (2 * i + 1)) +
      ((2:ℤ) ^ (12 * i + 6) + 2 ^ (4 * i + 4)) * sg c 1 (vz D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 4) * sg c (vy D κ (2 * i)) (vz D κ (2 * i + 1)) := by
  simp only [NT, e4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vg]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4_at_y2i1 (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vy D κ (2 * i + 1)) (e4 D κ i) =
      (2:ℤ) ^ (4 * i + 5) * sg c 0 (vy D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 5) * sg c (vz D κ (2 * i + 1)) (vy D κ (2 * i + 1)) := by
  simp only [NT, e4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vg]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4_at_y2im1 (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vy D κ (2 * i - 1)) (e4 D κ i) =
      (2:ℤ) ^ (4 * i + 2) * sg c (vz D κ (2 * i)) (vy D κ (2 * i - 1)) := by
  simp only [NT, e4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vg]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4_zero_y (D : NorCkt) (c : ℕ → Bool) (κ j p : ℕ) (hj : 1 ≤ j) (hjN : j ≤ D.N) (hp : p ≤ 2 * D.N + 1)
    (h1 : p ≠ 2 * j - 1) (h2 : p ≠ 2 * j) (h3 : p ≠ 2 * j + 1) : NT c (vy D κ p) (e4 D κ j) = 0 := by
  apply NT_zero
  unfold e4
  simp only [List.forall_mem_cons, vy, vz, vg]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem e4_zero_z (D : NorCkt) (c : ℕ → Bool) (κ j p : ℕ) (hj : 1 ≤ j) (hjN : j ≤ D.N) (hp : p ≤ 2 * D.N + 1)
    (h2 : p ≠ 2 * j) (h3 : p ≠ 2 * j + 1) : NT c (vz D κ p) (e4 D κ j) = 0 := by
  apply NT_zero
  unfold e4
  simp only [List.forall_mem_cons, vy, vz, vg]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem e4b_at_y0 (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vy D κ 0) (e4b D κ) = 16 * sg c (vz D κ 1) (vy D κ 0) + 4 * sg c 0 (vy D κ 0) +
      4 * sg c (vz D κ 0) (vy D κ 0) + 8 * sg c (vd κ) (vy D κ 0) := by
  simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vd, base]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4b_at_z0 (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vz D κ 0) (e4b D κ) = 4 * sg c (vy D κ 0) (vz D κ 0) + 2 * sg c 1 (vz D κ 0) +
      2 * sg c (vd (1 - κ)) (vz D κ 0) := by
  simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vd, base]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4b_at_z1 (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vz D κ 1) (e4b D κ) = 32 * sg c (vy D κ 1) (vz D κ 1) + 16 * sg c 1 (vz D κ 1) +
      16 * sg c (vy D κ 0) (vz D κ 1) := by
  simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vd, base]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4b_at_y1 (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vy D κ 1) (e4b D κ) = (if D.N = 0 then 64 * sg c 1 (vy D κ 1) else 0) +
      32 * sg c 0 (vy D κ 1) + 32 * sg c (vz D κ 1) (vy D κ 1) := by
  by_cases hN : D.N = 0
  · simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, hN, if_true]
    simp (disch := (simp only [vy, vz, vd, base]; omega)) only [if_neg, if_true, if_pos]
    push_cast
    ring
  · simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, hN, if_false]
    simp (disch := (simp only [vy, vz, vd, base]; omega)) only [if_neg, if_true, if_pos]
    push_cast
    ring

theorem e4b_at_ytop (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) (hN : 1 ≤ D.N) :
    NT c (vy D κ (2 * D.N + 1)) (e4b D κ) = (2:ℤ) ^ (4 * D.N + 6) * sg c 1 (vy D κ (2 * D.N + 1)) := by
  simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (simp only [vy, vz, vd, base]; omega)) only [if_neg, if_true, if_pos]
  push_cast
  ring

theorem e4b_zero_y (D : NorCkt) (c : ℕ → Bool) (κ p : ℕ) (hκ : κ < 2) (hp1 : 2 ≤ p) (hp2 : p ≤ 2 * D.N) :
    NT c (vy D κ p) (e4b D κ) = 0 := by
  apply NT_zero
  unfold e4b
  simp only [List.forall_mem_cons, vy, vz, vd, base]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem e4b_zero_z (D : NorCkt) (c : ℕ → Bool) (κ p : ℕ) (hκ : κ < 2) (hp1 : 2 ≤ p) (hp2 : p ≤ 2 * D.N + 1) :
    NT c (vz D κ p) (e4b D κ) = 0 := by
  apply NT_zero
  unfold e4b
  simp only [List.forall_mem_cons, vy, vz, vd, base]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem NT_y (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ p : ℕ) (hκ : κ < 2) (hp : p ≤ 2 * D.N + 1) :
    NT c (vy D κ p) (dissNet D).E = (s34 D : ℤ) * (NT c (vy D κ p) (e4b D κ) +
      ((List.range D.N).map (fun t => NT c (vy D κ p) (e4 D κ (t + 1)))).sum) :=
  NT_YZ D hW c κ _ hκ (by unfold vy; omega) (by unfold vy; omega)

theorem NT_z (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ p : ℕ) (hκ : κ < 2) (hp : p ≤ 2 * D.N + 1) :
    NT c (vz D κ p) (dissNet D).E = (s34 D : ℤ) * (NT c (vz D κ p) (e4b D κ) +
      ((List.range D.N).map (fun t => NT c (vz D κ p) (e4 D κ (t + 1)))).sum) :=
  NT_YZ D hW c κ _ hκ (by unfold vz; omega) (by unfold vz; omega)

theorem R_z0 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vz D κ 0) (dissNet D).E = (s34 D : ℤ) * (4 * sg c (vy D κ 0) (vz D κ 0) + 2 * sg c 1 (vz D κ 0) +
      2 * sg c (vd (1 - κ)) (vz D κ 0)) := by
  rw [NT_z D hW c κ 0 hκ (by omega), e4b_at_z0 D c κ hκ,
    lsum_zero D.N _ (fun t ht => e4_zero_z D c κ (t + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega))]
  ring

theorem R_y0 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vy D κ 0) (dissNet D).E = (s34 D : ℤ) * (16 * sg c (vz D κ 1) (vy D κ 0) + 4 * sg c 0 (vy D κ 0) +
      4 * sg c (vz D κ 0) (vy D κ 0) + 8 * sg c (vd κ) (vy D κ 0)) := by
  rw [NT_y D hW c κ 0 hκ (by omega), e4b_at_y0 D c κ hκ,
    lsum_zero D.N _ (fun t ht => e4_zero_y D c κ (t + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  ring

theorem R_z1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vz D κ 1) (dissNet D).E = (s34 D : ℤ) * (32 * sg c (vy D κ 1) (vz D κ 1) + 16 * sg c 1 (vz D κ 1) +
      16 * sg c (vy D κ 0) (vz D κ 1)) := by
  rw [NT_z D hW c κ 1 hκ (by omega), e4b_at_z1 D c κ hκ,
    lsum_zero D.N _ (fun t ht => e4_zero_z D c κ (t + 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega))]
  ring

theorem R_z_even (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vz D κ (2 * i)) (dissNet D).E = (s34 D : ℤ) * (
      (2:ℤ) ^ (12 * i - 2) * sg c (vg D κ i 7) (vz D κ (2 * i)) +
      ((2:ℤ) ^ (12 * i - 2) + 2 ^ (4 * i + 2)) * sg c 1 (vz D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 2) * sg c (vy D κ (2 * i - 1)) (vz D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 3) * sg c (vy D κ (2 * i)) (vz D κ (2 * i))) := by
  rw [NT_z D hW c κ _ hκ (by omega), e4b_zero_z D c κ _ hκ (by omega) (by omega),
    lsum_single D.N (i - 1) _ (by omega) (fun t ht hti => e4_zero_z D c κ (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega))]
  rw [show i - 1 + 1 = i by omega, e4_at_z2i D c κ i hi hiN]
  ring

theorem R_y_even (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vy D κ (2 * i)) (dissNet D).E = (s34 D : ℤ) * (
      (2:ℤ) ^ (12 * i) * sg c (vg D κ i 8) (vy D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 4) * sg c (vz D κ (2 * i + 1)) (vy D κ (2 * i)) +
      ((2:ℤ) ^ (12 * i) + 2 ^ (4 * i + 3)) * sg c 0 (vy D κ (2 * i)) +
      (2:ℤ) ^ (4 * i + 3) * sg c (vz D κ (2 * i)) (vy D κ (2 * i))) := by
  rw [NT_y D hW c κ _ hκ (by omega), e4b_zero_y D c κ _ hκ (by omega) (by omega),
    lsum_single D.N (i - 1) _ (by omega) (fun t ht hti => e4_zero_y D c κ (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
  rw [show i - 1 + 1 = i by omega, e4_at_y2i D c κ i hi hiN]
  ring

theorem R_z_odd (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    NT c (vz D κ (2 * i + 1)) (dissNet D).E = (s34 D : ℤ) * (
      (2:ℤ) ^ (12 * i + 6) * sg c (vg D κ i 6) (vz D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 5) * sg c (vy D κ (2 * i + 1)) (vz D κ (2 * i + 1)) +
      ((2:ℤ) ^ (12 * i + 6) + 2 ^ (4 * i + 4)) * sg c 1 (vz D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 4) * sg c (vy D κ (2 * i)) (vz D κ (2 * i + 1))) := by
  rw [NT_z D hW c κ _ hκ (by omega), e4b_zero_z D c κ _ hκ (by omega) (by omega),
    lsum_single D.N (i - 1) _ (by omega) (fun t ht hti => e4_zero_z D c κ (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega))]
  rw [show i - 1 + 1 = i by omega, e4_at_z2i1 D c κ i hi hiN]
  ring

theorem R_y_odd (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hiN : i ≤ D.N) :
    NT c (vy D κ (2 * i + 1)) (dissNet D).E = (s34 D : ℤ) * (
      (2:ℤ) ^ (4 * i + 5) * sg c 0 (vy D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 5) * sg c (vz D κ (2 * i + 1)) (vy D κ (2 * i + 1)) +
      (2:ℤ) ^ (4 * i + 6) * (if i < D.N then sg c (vz D κ (2 * i + 2)) (vy D κ (2 * i + 1)) else sg c 1 (vy D κ (2 * i + 1)))) := by
  rw [NT_y D hW c κ _ hκ (by omega)]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [show 2 * 0 + 1 = 1 by rfl, e4b_at_y1 D c κ hκ]
    by_cases hN : D.N = 0
    · rw [hN, List.range_zero, List.map_nil, List.sum_nil]
      simp only [if_true, show ¬ (0:ℕ) < 0 by omega, if_false]
      ring
    · rw [lsum_single D.N 0 _ (by omega) (fun t ht hti => e4_zero_y D c κ (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
      have := e4_at_y2im1 D c κ 1 (by omega) (by omega)
      simp only [show 2 * 1 - 1 = 1 by rfl, show 2 * 1 = 2 by rfl] at this
      simp only [show (0:ℕ) + 1 = 1 by rfl, this, hN, if_false, show 0 < D.N by omega, if_true]
      norm_num
  · by_cases hiN' : i < D.N
    · rw [e4b_zero_y D c κ _ hκ (by omega) (by omega),
        lsum_two D.N (i - 1) i _ (by omega) hiN' (fun t ht h1 h2 => e4_zero_y D c κ (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
      rw [show i - 1 + 1 = i by omega, e4_at_y2i1 D c κ i hi hiN]
      have := e4_at_y2im1 D c κ (i + 1) (by omega) (by omega)
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega, show 2 * (i + 1) = 2 * i + 2 by omega,
        show 4 * (i + 1) + 2 = 4 * i + 6 by omega] at this
      rw [this, if_pos hiN']
      ring
    · have hNi : i = D.N := by omega
      rw [lsum_single D.N (i - 1) _ (by omega) (fun t ht h1 => e4_zero_y D c κ (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
      rw [show i - 1 + 1 = i by omega, e4_at_y2i1 D c κ i hi hiN, if_neg hiN']
      subst hNi
      rw [e4b_at_ytop D c κ hκ hi]
      ring

end KL3

namespace KL3

theorem sg_of_eq (c : ℕ → Bool) (u v : ℕ) (h : c u = c v) : sg c u v = 1 := by simp [sg, h]
theorem sg_of_ne (c : ℕ → Bool) (u v : ℕ) (h : c u ≠ c v) : sg c u v = -1 := by simp [sg, h]
theorem sg_cases (c : ℕ → Bool) (u v : ℕ) : sg c u v = 1 ∨ sg c u v = -1 := by
  unfold sg; split_ifs <;> simp

theorem tie (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (v : ℕ) (h2 : 2 ≤ v) (hv : v < nV D)
    (t : Bool) (b : ℕ) (hb : (dissNet D).biasNbr c v = [(t, b)]) (hL : (dissNet D).lookW v < b)
    (hR : 0 ≤ NT c v (dissNet D).E) (ht : t ≠ c v) : False := by
  have h := robust D c hc v h2 hv
  rw [hb, bDis_single, if_neg ht] at h
  have : ((dissNet D).lookW v : ℤ) < b := by exact_mod_cast hL
  linarith

theorem lookW_zero (D : NorCkt) (hW : D.WF) (v : ℕ) (h1 : v ≠ 1)
    (hr : ∀ κ < 2, (∀ k, 1 ≤ k → k ≤ D.n → v ≠ vx D κ k ∧ v ≠ v7 D κ k 4) ∧ (∀ j ≤ 2 * D.N + 1, v ≠ vy D κ j) ∧
      (∀ i, 1 ≤ i → i ≤ D.N → v ≠ vg D κ i 1 ∧ v ≠ vg D κ i 2)) : (dissNet D).lookW v = 0 := by
  by_contra h
  rcases (lookW_bound D hW).2.2.2.2 v h with h' | ⟨κ, hκ, ⟨k, hk1, hk2, hk⟩ | ⟨j, hj, hj'⟩ | ⟨i, hi1, hi2, hi⟩⟩
  · exact h1 h'
  · rcases hk with hk | hk
    · exact ((hr κ hκ).1 k hk1 hk2).1 hk
    · exact ((hr κ hκ).1 k hk1 hk2).2 hk
  · exact (hr κ hκ).2.1 j hj hj'
  · rcases hi with hi | hi
    · exact ((hr κ hκ).2.2 i hi1 hi2).1 hi
    · exact ((hr κ hκ).2.2 i hi1 hi2).2 hi

theorem lookW_z (D : NorCkt) (hW : D.WF) (κ p : ℕ) (hκ : κ < 2) (hp : p ≤ 2 * D.N + 1) :
    (dissNet D).lookW (vz D κ p) = 0 := by
  apply lookW_zero D hW _ (by unfold vz base; omega)
  intro κ' hκ'
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
    refine ⟨fun k hk1 hk2 => ⟨?_, ?_⟩, fun j hj => ?_, fun i hi1 hi2 => ⟨?_, ?_⟩⟩ <;>
    simp only [vz, vx, v7, vy, vg, base, blkSize] <;> omega

theorem lookW_y (D : NorCkt) (hW : D.WF) (κ p : ℕ) (hκ : κ < 2) (hp : p ≤ 2 * D.N + 1) :
    (dissNet D).lookW (vy D κ p) < b9 D := (lookW_bound D hW).2.2.1 κ hκ p hp

theorem blk_t (c : ℕ → Bool) (u : ℕ) (h : BNet.blk c u = true) : c u = c 0 := by
  unfold BNet.blk at h; simpa using h

theorem blk_f (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u : ℕ) (h : BNet.blk c u = false) : c u = c 1 := by
  unfold BNet.blk at h
  revert h h01; cases c u <;> cases c 0 <;> cases c 1 <;> simp

theorem blk_of_t (c : ℕ → Bool) (u : ℕ) (h : c u = c 0) : BNet.blk c u = true := by
  unfold BNet.blk; simp [h]

theorem blk_of_f (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u : ℕ) (h : c u = c 1) : BNet.blk c u = false := by
  unfold BNet.blk; rw [h]; revert h01; cases c 0 <;> cases c 1 <;> simp

theorem col_ne (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u : ℕ) : c u = c 0 ∨ c u = c 1 := by
  revert h01; cases c u <;> cases c 0 <;> cases c 1 <;> simp

theorem rawCol_t (c : ℕ → Bool) : rawCol c true = c 0 := rfl
theorem rawCol_f (c : ℕ → Bool) : rawCol c false = c 1 := rfl

theorem vy_lt (D : NorCkt) (κ p : ℕ) (hκ : κ < 2) (hp : p ≤ 2 * D.N + 1) : 2 ≤ vy D κ p ∧ vy D κ p < nV D := by
  unfold vy nV base blkSize
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem vz_lt (D : NorCkt) (κ p : ℕ) (hκ : κ < 2) (hp : p ≤ 2 * D.N + 1) : 2 ≤ vz D κ p ∧ vz D κ p < nV D := by
  unfold vz nV base blkSize
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem s34_pos (D : NorCkt) : (0 : ℤ) ≤ s34 D := by positivity

theorem b9_pos (D : NorCkt) : 0 < b9 D := by unfold b9; omega

theorem tie_y (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ p : ℕ) (hκ : κ < 2)
    (hp : p ≤ 2 * D.N + 1) (hR : 0 ≤ NT c (vy D κ p) (dissNet D).E)
    (ht : rawCol c (!unnat9 D c κ) ≠ c (vy D κ p)) : False :=
  tie D c hc _ (vy_lt D κ p hκ hp).1 (vy_lt D κ p hκ hp).2 _ _ ((bias_9 D hW c hc.1 κ hκ p hp).1)
    (lookW_y D hW κ p hκ hp) hR ht

theorem tie_z (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ p : ℕ) (hκ : κ < 2)
    (hp : p ≤ 2 * D.N + 1) (hR : 0 ≤ NT c (vz D κ p) (dissNet D).E)
    (ht : rawCol c (unnat9 D c κ) ≠ c (vz D κ p)) : False :=
  tie D c hc _ (vz_lt D κ p hκ hp).1 (vz_lt D κ p hκ hp).2 _ _ ((bias_9 D hW c hc.1 κ hκ p hp).2)
    (by rw [lookW_z D hW κ p hκ hp]; exact b9_pos D) hR ht

theorem p6 (i : ℕ) : (2:ℤ) ^ (4 * i + 6) = 2 * 2 ^ (4 * i + 5) := by
  rw [show 4 * i + 6 = (4 * i + 5) + 1 by ring, pow_succ]; ring
theorem p5 (i : ℕ) : (2:ℤ) ^ (4 * i + 5) = 2 * 2 ^ (4 * i + 4) := by
  rw [show 4 * i + 5 = (4 * i + 4) + 1 by ring, pow_succ]; ring
theorem p4 (i : ℕ) : (2:ℤ) ^ (4 * i + 4) = 2 * 2 ^ (4 * i + 3) := by
  rw [show 4 * i + 4 = (4 * i + 3) + 1 by ring, pow_succ]; ring
theorem p3 (i : ℕ) : (2:ℤ) ^ (4 * i + 3) = 2 * 2 ^ (4 * i + 2) := by
  rw [show 4 * i + 3 = (4 * i + 2) + 1 by ring, pow_succ]; ring

theorem top_black (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hu : unnat9 D c κ = false) : c (vy D κ (2 * D.N + 1)) = c 0 := by
  rcases col_ne c hc.1 (vy D κ (2 * D.N + 1)) with h | h
  · exact h
  · exfalso
    apply tie_y D hW c hc κ _ hκ le_rfl _ (by rw [hu, Bool.not_false, rawCol_t, h]; exact hc.1)
    rw [R_y_odd D hW c κ D.N hκ le_rfl, if_neg (lt_irrefl _), sg_of_ne c 0 _ (by rw [h]; exact hc.1),
      sg_of_eq c 1 _ h.symm, p6]
    have : (0:ℤ) < 2 ^ (4 * D.N + 5) := by positivity
    rcases sg_cases c (vz D κ (2 * D.N + 1)) (vy D κ (2 * D.N + 1)) with e | e <;> rw [e] <;> nlinarith [s34_pos D]

theorem nat_z1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hu : unnat9 D c κ = false) (hy1 : c (vy D κ 1) = c 0) : c (vz D κ 1) = c 1 := by
  rcases col_ne c hc.1 (vz D κ 1) with h | h
  · exfalso
    apply tie_z D hW c hc κ 1 hκ (by omega) _ (by rw [hu, rawCol_f, h]; exact Ne.symm hc.1)
    rw [R_z1 D hW c κ hκ, sg_of_eq c _ _ (hy1.trans h.symm), sg_of_ne c 1 _ (by rw [h]; exact Ne.symm hc.1)]
    rcases sg_cases c (vy D κ 0) (vz D κ 1) with e | e <;> rw [e] <;> nlinarith [s34_pos D]
  · exact h

theorem nat_y0 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hu : unnat9 D c κ = false) (hz1 : c (vz D κ 1) = c 1) : c (vy D κ 0) = c 0 := by
  rcases col_ne c hc.1 (vy D κ 0) with h | h
  · exact h
  · exfalso
    apply tie_y D hW c hc κ 0 hκ (by omega) _ (by rw [hu, Bool.not_false, rawCol_t, h]; exact hc.1)
    rw [R_y0 D hW c κ hκ, sg_of_eq c _ _ (hz1.trans h.symm), sg_of_ne c 0 _ (by rw [h]; exact hc.1)]
    rcases sg_cases c (vz D κ 0) (vy D κ 0) with e | e <;> rw [e] <;>
    rcases sg_cases c (vd κ) (vy D κ 0) with e' | e' <;> rw [e'] <;> nlinarith [s34_pos D]

theorem nat_z0 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hu : unnat9 D c κ = false) (hy0 : c (vy D κ 0) = c 0) : c (vz D κ 0) = c 1 := by
  rcases col_ne c hc.1 (vz D κ 0) with h | h
  · exfalso
    apply tie_z D hW c hc κ 0 hκ (by omega) _ (by rw [hu, rawCol_f, h]; exact Ne.symm hc.1)
    rw [R_z0 D hW c κ hκ, sg_of_eq c _ _ (hy0.trans h.symm), sg_of_ne c 1 _ (by rw [h]; exact Ne.symm hc.1)]
    rcases sg_cases c (vd (1 - κ)) (vz D κ 0) with e | e <;> rw [e] <;> nlinarith [s34_pos D]
  · exact h

theorem final_y0' (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hy1 : c (vy D κ 1) = c 0) : c (vy D κ 0) = c 0 := by
  cases hu : unnat9 D c κ
  · exact nat_y0 D hW c hc κ hκ hu (nat_z1 D hW c hc κ hκ hu hy1)
  · rcases col_ne c hc.1 (vy D κ 0) with h | h
    · exact h
    · exfalso
      have hz1 : c (vz D κ 1) = c 0 := by
        rcases col_ne c hc.1 (vz D κ 1) with h' | h'
        · exact h'
        · exfalso
          apply tie_z D hW c hc κ 1 hκ (by omega) _ (by rw [hu, rawCol_t, h']; exact hc.1)
          rw [R_z1 D hW c κ hκ, sg_of_ne c _ _ (by rw [hy1, h']; exact hc.1), sg_of_eq c 1 _ h'.symm,
            sg_of_eq c (vy D κ 0) _ (h.trans h'.symm)]
          nlinarith [s34_pos D]
      apply tie_y D hW c hc κ 1 hκ (by omega) _ (by rw [hu, Bool.not_true, rawCol_f, hy1]; exact Ne.symm hc.1)
      have := R_y_odd D hW c κ 0 hκ (by omega)
      simp only [show 2 * 0 + 1 = 1 by rfl, show 4 * 0 + 5 = 5 by rfl, show 4 * 0 + 6 = 6 by rfl] at this
      rw [this, sg_of_eq c 0 _ hy1.symm, sg_of_eq c _ _ (hz1.trans hy1.symm)]
      split_ifs
      · rcases sg_cases c (vz D κ (2 * 0 + 2)) (vy D κ 1) with e | e <;> rw [e] <;> nlinarith [s34_pos D]
      · rcases sg_cases c 1 (vy D κ 1) with e | e <;> rw [e] <;> nlinarith [s34_pos D]

theorem un_chain (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hu : unnat9 D c κ = true) (hd : c (vd κ) = c 0) (hdb : c (vd (1 - κ)) = c 1) :
    ∀ i ≤ D.N, c (vy D κ (2 * i + 1)) = c 1 ∧ c (vz D κ (2 * i + 1)) = c 0 := by
  have h01 := hc.1
  have hz0 : c (vz D κ 0) = c 0 := by
    rcases col_ne c h01 (vz D κ 0) with h | h
    · exact h
    · exfalso
      apply tie_z D hW c hc κ 0 hκ (by omega) _ (by rw [hu, rawCol_t, h]; exact h01)
      rw [R_z0 D hW c κ hκ, sg_of_eq c 1 _ h.symm, sg_of_eq c _ _ (hdb.trans h.symm)]
      apply mul_nonneg (s34_pos D)
      rcases sg_cases c (vy D κ 0) (vz D κ 0) with e | e <;> rw [e] <;> linarith
  have hy0 : c (vy D κ 0) = c 1 := by
    rcases col_ne c h01 (vy D κ 0) with h | h
    · exfalso
      apply tie_y D hW c hc κ 0 hκ (by omega) _ (by rw [hu, Bool.not_true, rawCol_f, h]; exact Ne.symm h01)
      rw [R_y0 D hW c κ hκ, sg_of_eq c 0 _ h.symm, sg_of_eq c _ _ (hz0.trans h.symm), sg_of_eq c _ _ (hd.trans h.symm)]
      apply mul_nonneg (s34_pos D)
      rcases sg_cases c (vz D κ 1) (vy D κ 0) with e | e <;> rw [e] <;> linarith
    · exact h
  have hz1 : c (vz D κ 1) = c 0 := by
    rcases col_ne c h01 (vz D κ 1) with h | h
    · exact h
    · exfalso
      apply tie_z D hW c hc κ 1 hκ (by omega) _ (by rw [hu, rawCol_t, h]; exact h01)
      rw [R_z1 D hW c κ hκ, sg_of_eq c 1 _ h.symm, sg_of_eq c _ _ (hy0.trans h.symm)]
      apply mul_nonneg (s34_pos D)
      rcases sg_cases c (vy D κ 1) (vz D κ 1) with e | e <;> rw [e] <;> linarith
  have yodd : ∀ i ≤ D.N, c (vz D κ (2 * i + 1)) = c 0 → c (vy D κ (2 * i + 1)) = c 1 := by
    intro i hi hz
    rcases col_ne c h01 (vy D κ (2 * i + 1)) with h | h
    · exfalso
      apply tie_y D hW c hc κ (2 * i + 1) hκ (by omega) _ (by rw [hu, Bool.not_true, rawCol_f, h]; exact Ne.symm h01)
      rw [R_y_odd D hW c κ i hκ hi, sg_of_eq c 0 _ h.symm, sg_of_eq c _ _ (hz.trans h.symm), p6]
      apply mul_nonneg (s34_pos D)
      have : (0:ℤ) < 2 ^ (4 * i + 5) := by positivity
      split_ifs
      · rcases sg_cases c (vz D κ (2 * i + 2)) (vy D κ (2 * i + 1)) with e | e <;> rw [e] <;> linarith
      · rcases sg_cases c 1 (vy D κ (2 * i + 1)) with e | e <;> rw [e] <;> linarith
    · exact h
  intro i
  induction i with
  | zero => intro _; exact ⟨yodd 0 (by omega) hz1, hz1⟩
  | succ i ih =>
    intro hi
    have hy := (ih (by omega)).1
    have hze : c (vz D κ (2 * (i + 1))) = c 0 := by
      rcases col_ne c h01 (vz D κ (2 * (i + 1))) with h | h
      · exact h
      · exfalso
        apply tie_z D hW c hc κ (2 * (i + 1)) hκ (by omega) _ (by rw [hu, rawCol_t, h]; exact h01)
        rw [R_z_even D hW c κ (i + 1) hκ (by omega) hi, sg_of_eq c 1 _ h.symm,
          show 2 * (i + 1) - 1 = 2 * i + 1 by omega, sg_of_eq c _ _ (hy.trans h.symm), p3]
        apply mul_nonneg (s34_pos D)
        have : (0:ℤ) < 2 ^ (4 * (i + 1) + 2) := by positivity
        have : (0:ℤ) < 2 ^ (12 * (i + 1) - 2) := by positivity
        rcases sg_cases c (vg D κ (i + 1) 7) (vz D κ (2 * (i + 1))) with e | e <;> rw [e] <;>
        rcases sg_cases c (vy D κ (2 * (i + 1))) (vz D κ (2 * (i + 1))) with e' | e' <;> rw [e'] <;> linarith
    have hye : c (vy D κ (2 * (i + 1))) = c 1 := by
      rcases col_ne c h01 (vy D κ (2 * (i + 1))) with h | h
      · exfalso
        apply tie_y D hW c hc κ (2 * (i + 1)) hκ (by omega) _ (by rw [hu, Bool.not_true, rawCol_f, h]; exact Ne.symm h01)
        rw [R_y_even D hW c κ (i + 1) hκ (by omega) hi, sg_of_eq c 0 _ h.symm, sg_of_eq c _ _ (hze.trans h.symm), p4]
        apply mul_nonneg (s34_pos D)
        have : (0:ℤ) < 2 ^ (4 * (i + 1) + 3) := by positivity
        have : (0:ℤ) < 2 ^ (12 * (i + 1)) := by positivity
        rcases sg_cases c (vg D κ (i + 1) 8) (vy D κ (2 * (i + 1))) with e | e <;> rw [e] <;>
        rcases sg_cases c (vz D κ (2 * (i + 1) + 1)) (vy D κ (2 * (i + 1))) with e' | e' <;> rw [e'] <;> linarith
      · exact h
    have hzo : c (vz D κ (2 * (i + 1) + 1)) = c 0 := by
      rcases col_ne c h01 (vz D κ (2 * (i + 1) + 1)) with h | h
      · exact h
      · exfalso
        apply tie_z D hW c hc κ (2 * (i + 1) + 1) hκ (by omega) _ (by rw [hu, rawCol_t, h]; exact h01)
        rw [R_z_odd D hW c κ (i + 1) hκ (by omega) hi, sg_of_eq c 1 _ h.symm, sg_of_eq c _ _ (hye.trans h.symm), p5]
        apply mul_nonneg (s34_pos D)
        have : (0:ℤ) < 2 ^ (4 * (i + 1) + 4) := by positivity
        have : (0:ℤ) < 2 ^ (12 * (i + 1) + 6) := by positivity
        rcases sg_cases c (vg D κ (i + 1) 6) (vz D κ (2 * (i + 1) + 1)) with e | e <;> rw [e] <;>
        rcases sg_cases c (vy D κ (2 * (i + 1) + 1)) (vz D κ (2 * (i + 1) + 1)) with e' | e' <;> rw [e'] <;> linarith
    exact ⟨yodd (i + 1) hi hzo, hzo⟩

end KL3

namespace KL3

theorem e3_at_out (D : NorCkt) (c : ℕ → Bool) (κ j v : ℕ) (hv : 2 ≤ v)
    (hr : v < base D κ + D.n + 29 * (j - 1) ∨ base D κ + D.n + 29 * (j - 1) + 29 ≤ v) :
    NT c v (e3 D κ j) =
      (if vref D κ (D.inp j).1 = v then (2:ℤ) ^ (12 * j - 2) * (2 ^ 11 * (sg c 0 v + sg c (vg D κ j 1) v) +
        2 ^ 9 * (sg c 1 v + sg c (vg D κ j 21) v)) else 0) +
      (if vref D κ (D.inp j).2 = v then (2:ℤ) ^ (12 * j - 2) * (2 ^ 3 * (sg c 0 v + sg c (vg D κ j 2) v) +
        2 ^ 7 * (sg c 1 v + sg c (vg D κ j 22) v)) else 0) := by
  simp only [NT, e3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (first | omega | (simp only [vg]; omega))) only [if_neg, if_true]
  split_ifs <;> push_cast <;> ring

theorem e3_at_g0 (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) (hI1 : vref D κ (D.inp i).1 ≠ vg D κ i 0)
    (hI2 : vref D κ (D.inp i).2 ≠ vg D κ i 0) :
    NT c (vg D κ i 0) (e3 D κ i) = (2:ℤ) ^ (12 * i - 2) * (2 ^ 9 * (sg c (vg D κ i (8 + 2)) (vg D κ i 0) +
      sg c (vg D κ i (8 + 3)) (vg D κ i 0)) + 2 * (sg c (vg D κ i (8 + 6)) (vg D κ i 0) + sg c (vg D κ i (8 + 7)) (vg D κ i 0)) +
      2 ^ 3 * (sg c (vg D κ i (8 + 10)) (vg D κ i 0) + sg c (vg D κ i (8 + 11)) (vg D κ i 0))) := by
  simp only [NT, e3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, hI1, hI2, if_false]
  simp (disch := (simp only [vg, base]; omega)) only [if_neg, if_true]
  push_cast
  ring

theorem sg_pair (c : ℕ → Bool) (a b v : ℕ) (h : c a ≠ c b) : sg c a v + sg c b v = 0 := by
  unfold sg
  revert h; cases c a <;> cases c b <;> cases c v <;> simp

theorem vx_lt (D : NorCkt) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) : 2 ≤ vx D κ k ∧ vx D κ k < nV D := by
  unfold vx nV base blkSize
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem NT_X (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    NT c (vx D κ k) (dissNet D).E = (s34 D : ℤ) *
      ((List.range D.N).map (fun t => NT c (vx D κ k) (e3 D κ (t + 1)))).sum := by
  have hN := hW.1
  have hb : base D 1 = base D 0 + blkSize D := by simp [base]
  have hb0 : base D 0 = 6 := by simp [base]
  have hbs : blkSize D = 6 * D.n + 33 * D.N + 4 * D.m + 4 := rfl
  have hx1 : vx D κ k = base D κ + (k - 1) := rfl
  set v := vx D κ k with hv
  have k01 : κ = 0 ∨ κ = 1 := by omega
  rw [NT_E, NT_e34, NT_e5', e2_zero c v (by rcases k01 with rfl | rfl <;> omega),
    e5c_zero c v (by rcases k01 with rfl | rfl <;> omega)]
  have hz5 : ∀ κ' < 2, ((List.range D.m).map (fun t => NT c v (e5k D κ' t))).sum = 0 := by
    intro κ' hκ'
    apply lsum_zero
    intro t ht
    apply e5k_zero D hW c κ' t v hκ' ht (by rcases k01 with rfl | rfl <;> omega)
    · rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
        simp only [vg] <;> omega
    · rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
        simp only [vg] <;> omega
    · unfold inU
      rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  rw [hz5 0 (by norm_num), hz5 1 (by norm_num)]
  rw [e6_zero D c v (by rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)]
  rw [e7_zero D hW c v (by rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)
    (by unfold inG; rcases k01 with rfl | rfl <;> omega)
    (by unfold inG; rcases k01 with rfl | rfl <;> omega)]
  have h4 : ∀ κ' < 2, ∀ t < D.N, NT c v (e4 D κ' (t + 1)) = 0 := by
    intro κ' hκ' t ht
    apply e4_zero D c κ' (t + 1) v (by omega) (by omega) (by rcases k01 with rfl | rfl <;> omega)
    · rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    all_goals rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [vg] <;> omega
  have h4b : ∀ κ' < 2, NT c v (e4b D κ') = 0 := by
    intro κ' hκ'
    apply e4b_zero D c κ' v hκ' (by rcases k01 with rfl | rfl <;> omega)
    rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  have h3 : ∀ t < D.N, NT c v (e3 D (1 - κ) (t + 1)) = 0 := by
    intro t ht
    apply e3_zero D hW c (1 - κ) (t + 1) v (by omega) (by omega) (by rcases k01 with rfl | rfl <;> omega)
    rcases k01 with rfl | rfl <;> simp only [Nat.sub_zero, Nat.sub_self] <;> omega
  rw [h4b 0 (by norm_num), h4b 1 (by norm_num)]
  rcases k01 with rfl | rfl
  · simp only [Nat.sub_zero] at h3
    rw [lsum_congr D.N (fun t => NT c v (e3 D 0 (t + 1)) + NT c v (e4 D 0 (t + 1))) (fun t => NT c v (e3 D 0 (t + 1)))
        (fun t ht => by rw [h4 0 (by norm_num) t ht]; ring),
      lsum_congr D.N (fun t => NT c v (e3 D 1 (t + 1)) + NT c v (e4 D 1 (t + 1))) (fun _ => 0)
        (fun t ht => by rw [h3 t ht, h4 1 (by norm_num) t ht]; ring), lsum_zero D.N _ (fun _ _ => rfl)]
    ring
  · simp only [Nat.sub_self] at h3
    rw [lsum_congr D.N (fun t => NT c v (e3 D 1 (t + 1)) + NT c v (e4 D 1 (t + 1))) (fun t => NT c v (e3 D 1 (t + 1)))
        (fun t ht => by rw [h4 1 (by norm_num) t ht]; ring),
      lsum_congr D.N (fun t => NT c v (e3 D 0 (t + 1)) + NT c v (e4 D 0 (t + 1))) (fun _ => 0)
        (fun t ht => by rw [h3 t ht, h4 0 (by norm_num) t ht]; ring), lsum_zero D.N _ (fun _ _ => rfl)]
    ring

theorem x_eq_lam (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hy : ∀ i ≤ D.N, c (vy D κ (2 * i + 1)) = c 1) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    c (vx D κ k) = c (v7 D κ k 4) := by
  have h01 := hc.1
  have hW' : D.WF := hW
  have hN := hW.1
  have h3 := hW.2.2
  set j := D.N - D.n + k with hj
  have hinp := h3 k hk hkn
  have hjr : vref D κ (D.inp j).1 = vx D κ k ∧ vref D κ (D.inp j).2 = vx D κ k := by
    rw [hj, hinp]; unfold vref; simp only; rw [if_neg (by omega)]; simp
  have h915 := (lem_4_4_9_15 D hW' hS c hc κ hκ j (by omega) (by omega)).2.2.2.2
    (blk_of_f c h01 _ (hy j (by omega)))
  obtain ⟨ha1, ha2, hs1, hs2⟩ := h915
  have ca1 := blk_f c h01 _ ha1
  have ca2 := blk_f c h01 _ ha2
  have cs1 := blk_t c _ hs1
  have cs2 := blk_t c _ hs2
  have hNT : NT c (vx D κ k) (dissNet D).E = 0 := by
    rw [NT_X D hW' c κ k hκ hk hkn]
    rw [lsum_single D.N (j - 1) _ (by omega)]
    · rw [show j - 1 + 1 = j by omega, e3_at_out D c κ j _ (vx_lt D κ k hκ hk hkn).1 (by unfold vx; omega),
        if_pos hjr.1, if_pos hjr.2, sg_pair c 0 _ _ (by rw [ca1]; exact h01), sg_pair c 0 _ _ (by rw [ca2]; exact h01),
        sg_pair c 1 _ _ (by rw [cs1]; exact Ne.symm h01), sg_pair c 1 _ _ (by rw [cs2]; exact Ne.symm h01)]
      ring
    · intro t ht htj
      rw [e3_at_out D c κ (t + 1) _ (vx_lt D κ k hκ hk hkn).1 (by unfold vx; omega)]
      have hr := vref_rng D hW' κ (t + 1) (by omega) (by omega)
      have hne : ∀ r, (r = (D.inp (t + 1)).1 ∨ r = (D.inp (t + 1)).2) → vref D κ r ≠ vx D κ k := by
        intro r hr'
        by_cases ht' : t + 1 ≤ D.N - D.n
        · obtain ⟨a1, a2, a3, a4⟩ := hW'.2.1 (t + 1) (by omega) ht'
          unfold vref vx vg
          rcases hr' with rfl | rfl
          · rw [if_pos a2]; omega
          · rw [if_pos a4]; omega
        · have hk' := h3 (t + 1 - (D.N - D.n)) (by omega) (by omega)
          rw [show D.N - D.n + (t + 1 - (D.N - D.n)) = t + 1 by omega] at hk'
          rw [hk'] at hr'
          unfold vref vx
          rcases hr' with rfl | rfl <;> simp only <;> rw [if_neg (by omega)] <;> omega
      rw [if_neg (hne _ (Or.inl rfl)), if_neg (hne _ (Or.inr rfl))]
      ring
  by_contra hne
  apply tie D c hc _ (vx_lt D κ k hκ hk hkn).1 (vx_lt D κ k hκ hk hkn).2 _ _ ((bias_8 D hW' c h01 κ hκ k hk hkn))
    ((lookW_bound D hW').2.1 κ hκ k hk hkn) (by rw [hNT]) (Ne.symm hne)

theorem lem_4_4_24 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ)
    (hκ : κ < 2) (hd : c (vd κ) = c 0) (hdb : c (vd (1 - κ)) = c 1) : unnat9 D c κ = false := by
  by_contra hu
  have hu' : unnat9 D c κ = true := by simpa using hu
  have hy := fun i hi => (un_chain D hW c hc κ hκ hu' hd hdb i hi).1
  have hxl : inX D c κ = lamX D c κ := by
    unfold inX lamX
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    unfold BNet.blk
    rw [x_eq_lam D hW hS c hc κ hκ hy (t + 1) (by omega) (by omega)]
  unfold unnat9 at hu'
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · simp [hxl] at hu'
  · simp [hxl] at hu'

end KL3

namespace KL3

theorem NT_Ureg (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ v : ℕ) (hκ : κ < 2) (hv : inU D κ v) :
    NT c v (dissNet D).E = (s5 D : ℤ) * ((List.range D.m).map (fun t => NT c v (e5k D κ t))).sum := by
  unfold inU at hv
  have hN := hW.1
  have hb : base D 1 = base D 0 + blkSize D := by simp [base]
  have hb0 : base D 0 = 6 := by simp [base]
  have hbs : blkSize D = 6 * D.n + 33 * D.N + 4 * D.m + 4 := rfl
  have k01 : κ = 0 ∨ κ = 1 := by omega
  rw [NT_E, NT_e34, NT_e5', e2_zero c v (by rcases k01 with rfl | rfl <;> omega),
    e5c_zero c v (by rcases k01 with rfl | rfl <;> omega)]
  have hz5 : ((List.range D.m).map (fun t => NT c v (e5k D (1 - κ) t))).sum = 0 := by
    apply lsum_zero
    intro t ht
    apply e5k_zero D hW c (1 - κ) t v (by omega) ht (by rcases k01 with rfl | rfl <;> omega)
    · rcases k01 with rfl | rfl <;> simp only [vg, Nat.sub_zero, Nat.sub_self] <;> omega
    · rcases k01 with rfl | rfl <;> simp only [vg, Nat.sub_zero, Nat.sub_self] <;> omega
    · unfold inU
      rcases k01 with rfl | rfl <;> simp only [Nat.sub_zero, Nat.sub_self] <;> omega
  rw [e6_zero D c v (by rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)]
  rw [e7_zero D hW c v (by rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)
    (by unfold inV7; rcases k01 with rfl | rfl <;> omega)
    (by unfold inG; rcases k01 with rfl | rfl <;> omega)
    (by unfold inG; rcases k01 with rfl | rfl <;> omega)]
  have h4 : ∀ κ' < 2, ∀ t < D.N, NT c v (e3 D κ' (t + 1)) + NT c v (e4 D κ' (t + 1)) = 0 := by
    intro κ' hκ' t ht
    rw [e3_zero D hW c κ' (t + 1) v (by omega) (by omega) (by rcases k01 with rfl | rfl <;> omega)
      (by rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega)]
    rw [e4_zero D c κ' (t + 1) v (by omega) (by omega) (by rcases k01 with rfl | rfl <;> omega)]
    · simp
    · rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    all_goals rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [vg] <;> omega
  have h4b : ∀ κ' < 2, NT c v (e4b D κ') = 0 := by
    intro κ' hκ'
    apply e4b_zero D c κ' v hκ' (by rcases k01 with rfl | rfl <;> omega)
    rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  rw [h4b 0 (by norm_num), h4b 1 (by norm_num), lsum_zero D.N _ (h4 0 (by norm_num)), lsum_zero D.N _ (h4 1 (by norm_num))]
  rcases k01 with rfl | rfl
  · simp only [Nat.sub_zero] at hz5; rw [hz5]; ring
  · simp only [Nat.sub_self] at hz5; rw [hz5]; ring

theorem e5k_zero_u (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ t i j : ℕ) (hκ : κ < 2) (ht : t < D.m) (hi : 1 ≤ i) (him : i ≤ D.m)
    (hj : 13 ≤ j) (hj' : j ≤ 16) (hti : t + 1 ≠ i) : NT c (vu D κ i j) (e5k D κ t) = 0 := by
  have hN := hW.1
  apply NT_zero
  unfold e5k
  simp only [List.forall_mem_cons, vg, vu, vd, base]
  repeat' constructor
  all_goals first | omega | (intro x hx; simp at hx)

theorem NT_u (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i j : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m)
    (hj : 13 ≤ j) (hj' : j ≤ 16) : NT c (vu D κ i j) (dissNet D).E = (s5 D : ℤ) * NT c (vu D κ i j) (e5k D κ (i - 1)) := by
  rw [NT_Ureg D hW c κ _ hκ (by unfold inU vu; omega),
    lsum_single D.m (i - 1) _ (by omega) (fun t ht hti => e5k_zero_u D hW c κ t i j hκ ht hi him hj hj' (by omega))]

theorem e5k_u13 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) :
    NT c (vu D κ i 13) (e5k D κ (i - 1)) = (4:ℤ) ^ i * (sg c (vg D κ i 0) (vu D κ i 13) + sg c (vu D κ i 14) (vu D κ i 13)) := by
  have hN := hW.1
  simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, show i - 1 + 1 = i by omega]
  simp (disch := (first | omega | (simp only [vg, vu, vd, base]; omega))) only [if_neg, if_true]
  push_cast; ring

theorem e5k_u14 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) :
    NT c (vu D κ i 14) (e5k D κ (i - 1)) = (4:ℤ) ^ i * (sg c (vu D κ i 13) (vu D κ i 14) + sg c (vd κ) (vu D κ i 14)) := by
  have hN := hW.1
  simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, show i - 1 + 1 = i by omega]
  simp (disch := (first | omega | (simp only [vg, vu, vd, base]; omega))) only [if_neg, if_true]
  push_cast; ring

theorem e5k_u15 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) :
    NT c (vu D κ i 15) (e5k D κ (i - 1)) =
      (4:ℤ) ^ i * (sg c (vg D κ (D.m + i) 0) (vu D κ i 15) + sg c (vu D κ i 16) (vu D κ i 15)) := by
  have hN := hW.1
  simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, show i - 1 + 1 = i by omega]
  simp (disch := (first | omega | (simp only [vg, vu, vd, base]; omega))) only [if_neg, if_true]
  push_cast; ring

theorem e5k_u16 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) :
    NT c (vu D κ i 16) (e5k D κ (i - 1)) = (4:ℤ) ^ i * (sg c (vu D κ i 15) (vu D κ i 16) + sg c (vd (1 - κ)) (vu D κ i 16)) := by
  have hN := hW.1
  simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, show i - 1 + 1 = i by omega]
  simp (disch := (first | omega | (simp only [vg, vu, vd, base]; omega))) only [if_neg, if_true]
  push_cast; ring

theorem vu_lt (D : NorCkt) (κ i j : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) (hj : 13 ≤ j) (hj' : j ≤ 16) :
    2 ≤ vu D κ i j ∧ vu D κ i j < nV D := by
  unfold vu nV base blkSize
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem lookW_u (D : NorCkt) (hW : D.WF) (κ i j : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (him : i ≤ D.m) (hj : 13 ≤ j) (hj' : j ≤ 16) :
    (dissNet D).lookW (vu D κ i j) = 0 := by
  have hN := hW.1
  apply lookW_zero D hW _ (by unfold vu base; omega)
  intro κ' hκ'
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
    refine ⟨fun k hk1 hk2 => ⟨?_, ?_⟩, fun j hj => ?_, fun i hi1 hi2 => ⟨?_, ?_⟩⟩ <;>
    simp only [vu, vx, v7, vy, vg, base, blkSize] <;> omega

theorem b14_pos (D : NorCkt) : 0 < b14 D := by unfold b14; omega
theorem s5_pos (D : NorCkt) : (0:ℤ) ≤ s5 D := by positivity

theorem chainB (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (a p q e : ℕ) (w : ℤ) (hw : 0 < w)
    (hp : 2 ≤ p ∧ p < nV D) (hq : 2 ≤ q ∧ q < nV D)
    (NTp : NT c p (dissNet D).E = (s5 D : ℤ) * (w * (sg c a p + sg c q p)))
    (NTq : NT c q (dissNet D).E = (s5 D : ℤ) * (w * (sg c p q + sg c e q)))
    (tp tq : Bool) (bp : (dissNet D).biasNbr c p = [(tp, b14 D)]) (bq : (dissNet D).biasNbr c q = [(tq, b14 D)])
    (lp : (dissNet D).lookW p = 0) (lq : (dissNet D).lookW q = 0) (htp : tp ≠ tq) (he : c e ≠ tq) : c p = tp := by
  have hq' : c q = tq := by
    by_contra h
    have hqe : c q = c e := by revert h he; cases c q <;> cases c e <;> cases tq <;> simp
    apply tie D c hc q hq.1 hq.2 tq _ bq (by rw [lq]; exact b14_pos D) _ (Ne.symm h)
    rw [NTq, sg_of_eq c e q hqe.symm]
    apply mul_nonneg (s5_pos D)
    rcases sg_cases c p q with h' | h' <;> rw [h'] <;> nlinarith
  by_contra h
  have hpq : c p = c q := by rw [hq']; revert h htp; cases c p <;> cases tp <;> cases tq <;> simp
  apply tie D c hc p hp.1 hp.2 tp _ bp (by rw [lp]; exact b14_pos D) _ (Ne.symm h)
  rw [NTp, sg_of_eq c q p hpq.symm]
  apply mul_nonneg (s5_pos D)
  rcases sg_cases c a p with h' | h' <;> rw [h'] <;> nlinarith

theorem chainA (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (a p q e : ℕ) (w : ℤ) (hw : 0 < w)
    (hp : 2 ≤ p ∧ p < nV D) (hq : 2 ≤ q ∧ q < nV D)
    (NTp : NT c p (dissNet D).E = (s5 D : ℤ) * (w * (sg c a p + sg c q p)))
    (NTq : NT c q (dissNet D).E = (s5 D : ℤ) * (w * (sg c p q + sg c e q)))
    (tp tq : Bool) (bp : (dissNet D).biasNbr c p = [(tp, b14 D)]) (bq : (dissNet D).biasNbr c q = [(tq, b14 D)])
    (lp : (dissNet D).lookW p = 0) (lq : (dissNet D).lookW q = 0) (htp : tp ≠ tq) (ha : tq = c a) : c q = c a := by
  have hpa : c p ≠ c a := by
    intro h
    apply tie D c hc p hp.1 hp.2 tp _ bp (by rw [lp]; exact b14_pos D) _ (by rw [h, ← ha]; exact htp)
    rw [NTp, sg_of_eq c a p h.symm]
    apply mul_nonneg (s5_pos D)
    rcases sg_cases c q p with h' | h' <;> rw [h'] <;> nlinarith
  have hqp : c q ≠ c p := by
    intro h
    apply tie D c hc q hq.1 hq.2 tq _ bq (by rw [lq]; exact b14_pos D) _ (by rw [h, ha]; exact Ne.symm hpa)
    rw [NTq, sg_of_eq c p q h.symm]
    apply mul_nonneg (s5_pos D)
    rcases sg_cases c e q with h' | h' <;> rw [h'] <;> nlinarith
  revert hpa hqp; cases c q <;> cases c p <;> cases c a <;> simp

theorem rawCol_blk (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u : ℕ) : rawCol c (BNet.blk c u) = c u := by
  cases h : BNet.blk c u
  · rw [rawCol_f, blk_f c h01 u h]
  · rw [rawCol_t, blk_t c u h]

theorem rawCol_not (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (b : Bool) : rawCol c (!b) ≠ rawCol c b := by
  cases b
  · exact h01
  · exact Ne.symm h01

theorem gate_ok_of_y (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ)
    (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hy : BNet.blk c (vy D κ (2 * i - 1)) = true) : gateOK D c κ i := by
  by_contra h
  have hz := (lem_4_4_9_15 D hW hS c hc κ hκ i hi hiN).2.2.2.1 h
  have := (lem_4_4_6_8 D hW hS c hc κ hκ).2.2.2.1 (2 * i) (by omega) (by omega) hz
  rw [hy] at this
  exact absurd this (by simp)

theorem u13_bad (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (him : i ≤ D.m) (hy : c (vy D κ (2 * i - 1)) = c 1) (hd : c (vd κ) = c 0) :
    c (vu D κ i 13) = c 0 := by
  have h01 := hc.1
  have hb := bias_14 D hW c h01 κ hκ i hi him
  have hyb : BNet.blk c (vy D κ (2 * i - 1)) = false := blk_of_f c h01 _ hy
  rw [hyb, Bool.false_and, Bool.false_and] at hb
  have := chainB D c hc (vg D κ i 0) (vu D κ i 13) (vu D κ i 14) (vd κ) ((4:ℤ) ^ i) (by positivity)
    (vu_lt D κ i 13 hκ hi him (by omega) (by omega)) (vu_lt D κ i 14 hκ hi him (by omega) (by omega))
    (by rw [NT_u D hW c κ i 13 hκ hi him (by omega) (by omega), e5k_u13 D hW c κ i hκ hi him])
    (by rw [NT_u D hW c κ i 14 hκ hi him (by omega) (by omega), e5k_u14 D hW c κ i hκ hi him])
    _ _ hb.2.1 hb.1 (lookW_u D hW κ i 13 hκ hi him (by omega) (by omega)) (lookW_u D hW κ i 14 hκ hi him (by omega) (by omega))
    (rawCol_not c h01 false) (by rw [hd, rawCol_f]; exact h01)
  rw [this]; rfl

theorem u15_bad (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (him : i ≤ D.m) (hy : c (vy D κ (2 * (D.m + i) - 1)) = c 1) (hd : c (vd (1 - κ)) = c 1) :
    c (vu D κ i 15) = c 1 := by
  have h01 := hc.1
  have hb := bias_14 D hW c h01 κ hκ i hi him
  have hyb : BNet.blk c (vy D κ (2 * (D.m + i) - 1)) = false := blk_of_f c h01 _ hy
  rw [hyb, Bool.false_and] at hb
  have := chainB D c hc (vg D κ (D.m + i) 0) (vu D κ i 15) (vu D κ i 16) (vd (1 - κ)) ((4:ℤ) ^ i) (by positivity)
    (vu_lt D κ i 15 hκ hi him (by omega) (by omega)) (vu_lt D κ i 16 hκ hi him (by omega) (by omega))
    (by rw [NT_u D hW c κ i 15 hκ hi him (by omega) (by omega), e5k_u15 D hW c κ i hκ hi him])
    (by rw [NT_u D hW c κ i 16 hκ hi him (by omega) (by omega), e5k_u16 D hW c κ i hκ hi him])
    _ _ hb.2.2.1 hb.2.2.2 (lookW_u D hW κ i 15 hκ hi him (by omega) (by omega)) (lookW_u D hW κ i 16 hκ hi him (by omega) (by omega))
    (Ne.symm (rawCol_not c h01 false)) (by rw [hd, Bool.not_false, rawCol_t]; exact Ne.symm h01)
  rw [this]; rfl

theorem lem_4_4_25 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (H : ∀ i, 1 ≤ i → i ≤ 2 * D.m → BNet.blk c (vy D κ (2 * i - 1)) = true ∧
      BNet.blk c (vg D κ i 1) = !refBlk D c κ (D.inp i).1 ∧ BNet.blk c (vg D κ i 2) = !refBlk D c κ (D.inp i).2) :
    ∀ i, 1 ≤ i → i ≤ D.m → BNet.blk c (vu D κ i 14) = BNet.blk c (vg D κ i 0) ∧
      BNet.blk c (vu D κ i 16) = BNet.blk c (vg D κ (D.m + i) 0) := by
  have h01 := hc.1
  have hN := hW.1
  intro i hi him
  have hb := bias_14 D hW c h01 κ hκ i hi him
  obtain ⟨hy1, ha1, ha2⟩ := H i hi (by omega)
  obtain ⟨hy2, hb1, hb2⟩ := H (D.m + i) (by omega) (by omega)
  have g1 := gate_ok_of_y D hW hS c hc κ i hκ hi (by omega) hy1
  have g2 := gate_ok_of_y D hW hS c hc κ (D.m + i) hκ (by omega) (by omega) hy2
  unfold gateOK at g1 g2
  have e1 : (BNet.blk c (vy D κ (2 * i - 1)) && BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)) =
      BNet.blk c (vg D κ i 0) := by
    rw [hy1, ha1, ha2, g1]; cases refBlk D c κ (D.inp i).1 <;> cases refBlk D c κ (D.inp i).2 <;> rfl
  have e2 : (!(BNet.blk c (vy D κ (2 * (D.m + i) - 1)) &&
      !(BNet.blk c (vg D κ (D.m + i) 1) && BNet.blk c (vg D κ (D.m + i) 2)))) = BNet.blk c (vg D κ (D.m + i) 0) := by
    rw [hy2, hb1, hb2, g2]; cases refBlk D c κ (D.inp (D.m + i)).1 <;> cases refBlk D c κ (D.inp (D.m + i)).2 <;> rfl
  have e3 : (BNet.blk c (vy D κ (2 * (D.m + i) - 1)) &&
      !(BNet.blk c (vg D κ (D.m + i) 1) && BNet.blk c (vg D κ (D.m + i) 2))) = !BNet.blk c (vg D κ (D.m + i) 0) := by
    rw [← e2, Bool.not_not]
  rw [e1] at hb
  rw [e2, e3] at hb
  have c14 := chainA D c hc (vg D κ i 0) (vu D κ i 13) (vu D κ i 14) (vd κ) ((4:ℤ) ^ i) (by positivity)
    (vu_lt D κ i 13 hκ hi him (by omega) (by omega)) (vu_lt D κ i 14 hκ hi him (by omega) (by omega))
    (by rw [NT_u D hW c κ i 13 hκ hi him (by omega) (by omega), e5k_u13 D hW c κ i hκ hi him])
    (by rw [NT_u D hW c κ i 14 hκ hi him (by omega) (by omega), e5k_u14 D hW c κ i hκ hi him])
    _ _ hb.2.1 hb.1 (lookW_u D hW κ i 13 hκ hi him (by omega) (by omega)) (lookW_u D hW κ i 14 hκ hi him (by omega) (by omega))
    (rawCol_not c h01 _) (rawCol_blk c h01 _)
  have c16 := chainA D c hc (vg D κ (D.m + i) 0) (vu D κ i 15) (vu D κ i 16) (vd (1 - κ)) ((4:ℤ) ^ i) (by positivity)
    (vu_lt D κ i 15 hκ hi him (by omega) (by omega)) (vu_lt D κ i 16 hκ hi him (by omega) (by omega))
    (by rw [NT_u D hW c κ i 15 hκ hi him (by omega) (by omega), e5k_u15 D hW c κ i hκ hi him])
    (by rw [NT_u D hW c κ i 16 hκ hi him (by omega) (by omega), e5k_u16 D hW c κ i hκ hi him])
    _ _ hb.2.2.1 hb.2.2.2 (lookW_u D hW κ i 15 hκ hi him (by omega) (by omega)) (lookW_u D hW κ i 16 hκ hi him (by omega) (by omega))
    (rawCol_not c h01 _)
    (rawCol_blk c h01 _)
  unfold BNet.blk
  rw [c14, c16]
  exact ⟨rfl, rfl⟩

end KL3

namespace KL3

def e7k (D : NorCkt) (κ t : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(vd κ, v7 D κ (t + 1) 1, 4 ^ (t + 1)), (vd κ, 1, 4 ^ (t + 1)), (1, v7 D κ (t + 1) 1, 4 ^ (t + 1)),
   (v7 D κ (t + 1) 1, vg D κ (2 * D.m + (t + 1)) 0, 1), (v7 D κ (t + 1) 1, v7 D κ (t + 1) 3, 2),
   (vg D κ (2 * D.m + (t + 1)) 0, v7 D κ (t + 1) 3, 1), (vg D κ (2 * D.m + D.n + (t + 1)) 0, v7 D κ (t + 1) 3, 1),
   (v7 D κ (t + 1) 2, vg D κ (2 * D.m + D.n + (t + 1)) 0, 1), (v7 D κ (t + 1) 2, v7 D κ (t + 1) 3, 2),
   (v7 D κ (t + 1) 2, v7 D κ (t + 1) 0, 2), (v7 D κ (t + 1) 2, 0, 2), (v7 D κ (t + 1) 3, v7 D (1 - κ) (t + 1) 4, 1)]

theorem NT_e7 (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    NT c v (e7 D) = ((List.range D.n).map (fun t => NT c v (e7k D 0 t))).sum +
      ((List.range D.n).map (fun t => NT c v (e7k D 1 t))).sum := by
  unfold e7
  simp only [NT_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem e7k_at (D : NorCkt) (c : ℕ → Bool) (κ t v : ℕ) (hκ : κ < 2) (hv : 4 ≤ v) (h0 : ¬ inV7 D κ v)
    (h1 : ¬ inV7 D (1 - κ) v) (ht : t < D.n) :
    NT c v (e7k D κ t) =
      (if vg D κ (2 * D.m + (t + 1)) 0 = v then (sg c (v7 D κ (t + 1) 1) v + sg c (v7 D κ (t + 1) 3) v) else 0) +
      (if vg D κ (2 * D.m + D.n + (t + 1)) 0 = v then (sg c (v7 D κ (t + 1) 3) v + sg c (v7 D κ (t + 1) 2) v) else 0) := by
  unfold inV7 at h0 h1
  simp only [NT, e7k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (first | omega | (simp only [v7, vd]; omega))) only [if_neg, if_true]
  split_ifs <;> push_cast <;> ring

theorem e5k_at (D : NorCkt) (c : ℕ → Bool) (κ t v : ℕ) (hκ : κ < 2) (ht : t < D.m) (hv : 4 ≤ v) (hU : ¬ inU D κ v) :
    NT c v (e5k D κ t) =
      (if vg D κ (t + 1) 0 = v then (4:ℤ) ^ (t + 1) * (sg c 1 v + sg c (vu D κ (t + 1) 13) v) else 0) +
      (if vg D κ (D.m + (t + 1)) 0 = v then (4:ℤ) ^ (t + 1) * (sg c 0 v + sg c (vu D κ (t + 1) 15) v) else 0) := by
  unfold inU at hU
  simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
  simp (disch := (first | omega | (simp only [vu, vd]; omega))) only [if_neg, if_true]
  split_ifs <;> push_cast <;> ring

theorem vref_eq_g (D : NorCkt) (hW : D.WF) (κ j i : ℕ) (hj : 1 ≤ j) (hjN : j ≤ D.N) (hi : 1 ≤ i) (hiN : i ≤ D.N)
    (r : ℕ) (hr : r = (D.inp j).1 ∨ r = (D.inp j).2) (h : vref D κ r = vg D κ i 0) : j < i := by
  by_cases hj' : j ≤ D.N - D.n
  · obtain ⟨a1, a2, a3, a4⟩ := hW.2.1 j hj hj'
    unfold vref vg at h
    rcases hr with rfl | rfl
    · rw [if_pos a2] at h; omega
    · rw [if_pos a4] at h; omega
  · have hk := hW.2.2 (j - (D.N - D.n)) (by omega) (by omega)
    rw [show D.N - D.n + (j - (D.N - D.n)) = j by omega] at hk
    rw [hk] at hr
    unfold vref vg vx at h
    rcases hr with rfl | rfl <;> simp only at h <;> rw [if_neg (by omega)] at h <;> omega

theorem sg_pair_nonneg (c : ℕ → Bool) (a b v : ℕ) (h : c a = c v ∨ c b = c v) : 0 ≤ sg c a v + sg c b v := by
  rcases h with h | h
  · rw [sg_of_eq c a v h]; rcases sg_cases c b v with e | e <;> rw [e] <;> norm_num
  · rw [sg_of_eq c b v h]; rcases sg_cases c a v with e | e <;> rw [e] <;> norm_num

theorem c_of_blk_eq (c : ℕ → Bool) (a b : ℕ) (h : BNet.blk c a = BNet.blk c b) : c a = c b := by
  unfold BNet.blk at h
  revert h; cases c a <;> cases c b <;> cases c 0 <;> simp

theorem c_ne_of_blk_ne (c : ℕ → Bool) (a b : ℕ) (h : BNet.blk c a ≠ BNet.blk c b) : c a ≠ c b := by
  intro h'; apply h; unfold BNet.blk; rw [h']

theorem blk_of_rawCol (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (X : Bool) (u : ℕ) (h : rawCol c X = c u) : BNet.blk c u = X := by
  cases X
  · rw [rawCol_f] at h; exact blk_of_f c h01 u h.symm
  · rw [rawCol_t] at h; exact blk_of_t c u h.symm

theorem vg0_lt (D : NorCkt) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) : 2 ≤ vg D κ i 0 ∧ vg D κ i 0 < nV D := by
  unfold vg nV base blkSize
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem lookW_g0 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).lookW (vg D κ i 0) = 0 := by
  apply lookW_zero D hW _ (by unfold vg base; omega)
  intro κ' hκ'
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;>
    refine ⟨fun k hk1 hk2 => ⟨?_, ?_⟩, fun j hj => ?_, fun i hi1 hi2 => ⟨?_, ?_⟩⟩ <;>
    simp only [vx, v7, vy, vg, base, blkSize] <;> omega

theorem bad_gate (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ)
    (hκ : κ < 2) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hd : c (vd κ) = c 0) (hdb : c (vd (1 - κ)) = c 1)
    (hy : BNet.blk c (vy D κ (2 * i + 1)) = true) (hng : ¬ gateOK D c κ i) : False := by
  have h01 := hc.1
  have hN := hW.1
  have hz := (lem_4_4_9_15 D hW hS c hc κ hκ i hi hiN).2.2.2.1 hng
  have hy' := (lem_4_4_6_8 D hW hS c hc κ hκ).2.2.2.1 (2 * i) (by omega) (by omega) hz
  have hyall := (lem_4_4_6_8 D hW hS c hc κ hκ).2.2.2.2 (2 * i - 1) (by omega) hy'
  obtain ⟨⟨ha1, ha2⟩, h2⟩ := lem_4_4_16_19 D hW hS c hc κ hκ i hi hiN hy
  obtain ⟨-, -, -, -, hpairs⟩ := h2 hy'
  obtain ⟨p1, p2, p3⟩ := hpairs hng
  have hθ := (lem_4_4_6_8 D hW hS c hc κ hκ).2.1 (blk_of_t c _ hd)
  have k01 : κ = 0 ∨ κ = 1 := by omega
  set v := vg D κ i 0 with hv
  have hv4 : 4 ≤ v := by rw [hv]; unfold vg base; omega
  have hv6 : 6 ≤ v := by rw [hv]; unfold vg base; omega
  have hnU : ∀ κ' < 2, ¬ inU D κ' v := by
    intro κ' hκ'; unfold inU; rw [hv]; unfold vg
    rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] <;> omega
  have hnV : ∀ κ' < 2, ¬ inV7 D κ' v := by
    intro κ' hκ'; unfold inV7; rw [hv]; unfold vg
    rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] <;> omega

  have h34 : ∀ κ' < 2, ∀ t < D.N, 0 ≤ NT c v (e3 D κ' (t + 1)) + NT c v (e4 D κ' (t + 1)) := by
    intro κ' hκ' t ht
    rw [e4_zero D c κ' (t + 1) v (by omega) (by omega) (by omega)]
    rotate_left
    · rw [hv]; unfold vg; rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] <;> omega
    · rw [hv]; unfold vg; rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] <;> omega
    · rw [hv]; unfold vg; rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] <;> omega
    · rw [hv]; unfold vg; rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] <;> omega
    rw [add_zero]
    by_cases hκκ : κ' = κ
    · subst hκκ
      by_cases hti : t + 1 = i
      · rw [hti, hv, e3_at_g0 D c κ' i]
        · apply mul_nonneg (by positivity)
          have q1 := sg_pair_nonneg c (vg D κ' i (8 + 2)) (vg D κ' i (8 + 3)) (vg D κ' i 0)
            (by rcases p1 with h | h
                · exact Or.inl (c_of_blk_eq c _ _ h)
                · exact Or.inr (c_of_blk_eq c _ _ h))
          have q2 := sg_pair_nonneg c (vg D κ' i (8 + 6)) (vg D κ' i (8 + 7)) (vg D κ' i 0)
            (by rcases p2 with h | h
                · exact Or.inl (c_of_blk_eq c _ _ h)
                · exact Or.inr (c_of_blk_eq c _ _ h))
          have q3 := sg_pair_nonneg c (vg D κ' i (8 + 10)) (vg D κ' i (8 + 11)) (vg D κ' i 0)
            (by rcases p3 with h | h
                · exact Or.inl (c_of_blk_eq c _ _ h)
                · exact Or.inr (c_of_blk_eq c _ _ h))
          nlinarith
        · intro h; have := vref_eq_g D hW κ' i i hi hiN hi hiN _ (Or.inl rfl) h; omega
        · intro h; have := vref_eq_g D hW κ' i i hi hiN hi hiN _ (Or.inr rfl) h; omega
      · rw [e3_at_out D c κ' (t + 1) v (by omega) (by rw [hv]; unfold vg; omega)]
        have hz1 : ∀ r, (r = (D.inp (t + 1)).1 ∨ r = (D.inp (t + 1)).2) → vref D κ' r = v →
            c (vg D κ' (t + 1) 1) = c 1 ∧ c (vg D κ' (t + 1) 2) = c 1 ∧ c (vg D κ' (t + 1) 21) = c 0 ∧
            c (vg D κ' (t + 1) 22) = c 0 := by
          intro r hr h
          have hlt := vref_eq_g D hW κ' (t + 1) i (by omega) (by omega) hi hiN r hr h
          have hyw := (hyall (2 * (t + 1) + 1) (by omega)).1
          obtain ⟨b1, b2, b3, b4⟩ := (lem_4_4_9_15 D hW hS c hc κ' hκ' (t + 1) (by omega) (by omega)).2.2.2.2 hyw
          exact ⟨blk_f c h01 _ b1, blk_f c h01 _ b2, blk_t c _ b3, blk_t c _ b4⟩
        split_ifs with e1 e2 e2
        · obtain ⟨b1, b2, b3, b4⟩ := hz1 _ (Or.inl rfl) e1
          rw [sg_pair c 0 _ v (by rw [b1]; exact h01), sg_pair c 1 _ v (by rw [b3]; exact Ne.symm h01),
            sg_pair c 0 _ v (by rw [b2]; exact h01), sg_pair c 1 _ v (by rw [b4]; exact Ne.symm h01)]
          norm_num
        · obtain ⟨b1, b2, b3, b4⟩ := hz1 _ (Or.inl rfl) e1
          rw [sg_pair c 0 _ v (by rw [b1]; exact h01), sg_pair c 1 _ v (by rw [b3]; exact Ne.symm h01)]
          norm_num
        · obtain ⟨b1, b2, b3, b4⟩ := hz1 _ (Or.inr rfl) e2
          rw [sg_pair c 0 _ v (by rw [b2]; exact h01), sg_pair c 1 _ v (by rw [b4]; exact Ne.symm h01)]
          norm_num
        · norm_num
    · rw [e3_zero D hW c κ' (t + 1) v (by omega) (by omega) (by omega)]
      rw [hv]; unfold vg
      rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> first | omega | (simp only [base, blkSize]; omega)

  have h5 : ∀ κ' < 2, ∀ t < D.m, NT c v (e5k D κ' t) = 0 := by
    intro κ' hκ' t ht
    rw [e5k_at D c κ' t v hκ' ht hv4 (hnU κ' hκ')]
    have z1 : vg D κ' (t + 1) 0 = v → sg c 1 v + sg c (vu D κ' (t + 1) 13) v = 0 := by
      intro h
      have hκ'' : κ' = κ ∧ t + 1 = i := by
        rw [hv] at h; unfold vg at h
        rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] at h <;> omega
      obtain ⟨rfl, rfl⟩ := hκ''
      have hyc : c (vy D κ' (2 * (t + 1) - 1)) = c 1 := blk_f c h01 _ hy'
      rw [sg_pair c 1 _ v (by rw [u13_bad D hW c hc κ' (t + 1) hκ' (by omega) (by omega) hyc hd]; exact Ne.symm h01)]
    have z2 : vg D κ' (D.m + (t + 1)) 0 = v → sg c 0 v + sg c (vu D κ' (t + 1) 15) v = 0 := by
      intro h
      have hκ'' : κ' = κ ∧ D.m + (t + 1) = i := by
        rw [hv] at h; unfold vg at h
        rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] at h <;> omega
      obtain ⟨rfl, rfl⟩ := hκ''
      have hyc : c (vy D κ' (2 * (D.m + (t + 1)) - 1)) = c 1 := blk_f c h01 _ hy'
      rw [sg_pair c 0 _ v (by rw [u15_bad D hW c hc κ' (t + 1) hκ' (by omega) (by omega) hyc hdb]; exact h01)]
    split_ifs with e1 e2 e2
    · rw [z1 e1, z2 e2]; ring
    · rw [z1 e1]; ring
    · rw [z2 e2]; ring
    · ring

  have h7 : ∀ κ' < 2, ∀ t < D.n, NT c v (e7k D κ' t) = 0 := by
    intro κ' hκ' t ht
    rw [e7k_at D c κ' t v hκ' hv4 (hnV κ' hκ') (hnV (1 - κ') (by omega)) ht]
    have hκe : ∀ r, vg D κ' r 0 = v → r ≤ D.N → 1 ≤ r → κ' = κ := by
      intro r h hr hr1
      rw [hv] at h; unfold vg at h
      rcases k01 with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp only [base, blkSize] at h <;> omega
    split_ifs with e1 e2 e2
    · have := hκe _ e1 (by omega) (by omega); subst this
      rw [sg_pair c _ _ v (c_ne_of_blk_ne c _ _ (hθ (t + 1) (by omega) (by omega)).1),
        sg_pair c _ _ v (Ne.symm (c_ne_of_blk_ne c _ _ (hθ (t + 1) (by omega) (by omega)).2))]; ring
    · have := hκe _ e1 (by omega) (by omega); subst this
      rw [sg_pair c _ _ v (c_ne_of_blk_ne c _ _ (hθ (t + 1) (by omega) (by omega)).1)]; ring
    · have := hκe _ e2 (by omega) (by omega); subst this
      rw [sg_pair c _ _ v (Ne.symm (c_ne_of_blk_ne c _ _ (hθ (t + 1) (by omega) (by omega)).2))]; ring
    · ring
  have hNT : 0 ≤ NT c v (dissNet D).E := by
    rw [NT_E, NT_e34, NT_e5', e2_zero c v (by omega), e5c_zero c v hv4,
      e6_zero D c v hv4 (hnV 0 (by norm_num)) (hnV 1 (by norm_num)), NT_e7,
      lsum_zero D.m _ (h5 0 (by norm_num)), lsum_zero D.m _ (h5 1 (by norm_num)),
      lsum_zero D.n _ (h7 0 (by norm_num)), lsum_zero D.n _ (h7 1 (by norm_num))]
    rw [e4b_zero D c 0 v (by norm_num) hv4 (by rw [hv]; unfold vg; rcases k01 with rfl | rfl <;> simp only [base, blkSize] <;> omega),
      e4b_zero D c 1 v (by norm_num) hv4 (by rw [hv]; unfold vg; rcases k01 with rfl | rfl <;> simp only [base, blkSize] <;> omega)]
    have A0 := lsum_nonneg D.N _ (h34 0 (by norm_num))
    have A1 := lsum_nonneg D.N _ (h34 1 (by norm_num))
    have := s34_pos D
    nlinarith
  apply tie D c hc v (vg0_lt D κ i hκ hi hiN).1 (vg0_lt D κ i hκ hi hiN).2 _ _ (bias_15 D hW c h01 κ hκ i hi hiN)
    (by rw [lookW_g0 D hW κ i hκ hi hiN]; unfold b15; norm_num) hNT
  intro h
  apply hng
  unfold gateOK
  have := blk_of_rawCol c h01 _ _ h
  rw [this, ha1, ha2]
  cases refBlk D c κ (D.inp i).1 <;> cases refBlk D c κ (D.inp i).2 <;> rfl

end KL3

namespace KL3

theorem chunks34_zero_low (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (v : ℕ) (hv : 2 ≤ v) (hv' : v < 6) (κ' : ℕ) (hκ' : κ' < 2) :
    ((List.range D.N).map (fun t => NT c v (e3 D κ' (t + 1)) + NT c v (e4 D κ' (t + 1)))).sum = 0 := by
  apply lsum_zero
  intro t ht
  rw [e3_zero D hW c κ' (t + 1) v (by omega) (by omega) hv (Or.inl (by unfold base; omega)),
    e4_zero D c κ' (t + 1) v (by omega) (by omega) hv (Or.inl (by unfold base; omega))
      (by unfold vg base; omega) (by unfold vg base; omega) (by unfold vg base; omega)]
  ring

theorem NT_vU (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vU κ) (dissNet D).E = (s2 D : ℤ) * (sg c (vU (1 - κ)) (vU κ) + sg c (vd κ) (vU κ)) := by
  have hv : 4 ≤ vU κ ∧ vU κ < 6 := by unfold vU; omega
  rw [NT_E, NT_e34, NT_e5', chunks34_zero_low D hW c _ (by omega) hv.2 0 (by norm_num),
    chunks34_zero_low D hW c _ (by omega) hv.2 1 (by norm_num),
    e4b_zero D c 0 _ (by norm_num) hv.1 (Or.inl (by unfold base; omega)),
    e4b_zero D c 1 _ (by norm_num) hv.1 (Or.inl (by unfold base; omega)), e5c_zero c _ hv.1,
    lsum_zero D.m _ (fun t ht => e5k_zero D hW c 0 t _ (by norm_num) ht hv.1 (by unfold vg base; omega) (by unfold vg base; omega)
      (by unfold inU base; omega)),
    lsum_zero D.m _ (fun t ht => e5k_zero D hW c 1 t _ (by norm_num) ht hv.1 (by unfold vg base; omega) (by unfold vg base; omega)
      (by unfold inU base; omega)),
    e6_zero D c _ hv.1 (by unfold inV7 base; omega) (by unfold inV7 base; omega),
    e7_zero D hW c _ hv.1 (by unfold inV7 base; omega) (by unfold inV7 base; omega) (by unfold inG base; omega)
      (by unfold inG base; omega)]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · simp only [NT, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, vd, vU]
    norm_num
    left; ring
  · simp only [NT, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt, vd, vU]
    norm_num

theorem NT_e34_vd (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vd κ) (e34 D) =
      8 * sg c (vy D κ 0) (vd κ) + 8 * sg c 1 (vd κ) + 2 * sg c (vz D (1 - κ) 0) (vd κ) + 2 * sg c 0 (vd κ) := by
  have hv : 2 ≤ vd κ ∧ vd κ < 6 := by unfold vd; omega
  rw [NT_e34, chunks34_zero_low D hW c _ hv.1 hv.2 0 (by norm_num),
    chunks34_zero_low D hW c _ hv.1 hv.2 1 (by norm_num)]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
    simp (disch := (first | omega | (simp only [vy, vz, vd, vU, base]; omega))) only [if_neg, if_true]
    push_cast; ring
  · simp only [NT, e4b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
    simp (disch := (first | omega | (simp only [vy, vz, vd, vU, base]; omega))) only [if_neg, if_true]
    push_cast; ring

theorem NT_e2_vd (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vd κ) e2 = sg c (vU κ) (vd κ) + sg c 0 (vd κ) := by
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · simp only [NT, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
    simp (disch := (first | omega | (simp only [vd, vU]; omega))) only [if_neg, if_true]
    push_cast; ring
  · simp only [NT, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
    simp (disch := (first | omega | (simp only [vd, vU]; omega))) only [if_neg, if_true]
    push_cast; ring

theorem lookW_low (D : NorCkt) (hW : D.WF) (v : ℕ) (hv : 2 ≤ v) (hv' : v < 6) : (dissNet D).lookW v = 0 := by
  apply lookW_zero D hW v (by omega)
  intro κ hκ
  refine ⟨fun k _ _ => ⟨?_, ?_⟩, fun j _ => ?_, fun i _ _ => ⟨?_, ?_⟩⟩ <;> simp only [vx, v7, vy, vg, base] <;> omega

theorem scale_level (D : NorCkt) (a b e f g : ℤ)
    (hb : -(relTot (e34 D) : ℤ) ≤ b) (he : -(relTot (e5 D) : ℤ) ≤ e) (hf : -(relTot (e6 D) : ℤ) ≤ f)
    (hg : -(relTot (e7 D) : ℤ) ≤ g)
    (h : (s2 D : ℤ) * a + (s34 D : ℤ) * b + (s5 D : ℤ) * e + (s6 D : ℤ) * f + (s7 D : ℤ) * g ≤ 0) :
    a ≤ 0 ∧ (a = 0 → b ≤ 0) ∧ (a = 0 → b = 0 → e ≤ 0) := by
  have d2 : (s2 D : ℤ) = 8 * ((lightG D : ℤ) + s7 D * relTot (e7 D) + s6 D * relTot (e6 D) + s5 D * relTot (e5 D) +
      s34 D * relTot (e34 D)) + 1 := by
    have e : s2 D = 8 * (lightG D + s7 D * relTot (e7 D) + s6 D * relTot (e6 D) + s5 D * relTot (e5 D) +
      s34 D * relTot (e34 D)) + 1 := rfl
    rw [e]; push_cast; ring
  have d34 : (s34 D : ℤ) = 8 * ((lightG D : ℤ) + s7 D * relTot (e7 D) + s6 D * relTot (e6 D) + s5 D * relTot (e5 D)) + 1 := by
    have e : s34 D = 8 * (lightG D + s7 D * relTot (e7 D) + s6 D * relTot (e6 D) + s5 D * relTot (e5 D)) + 1 := rfl
    rw [e]; push_cast; ring
  have d5 : (s5 D : ℤ) = 8 * ((lightG D : ℤ) + s7 D * relTot (e7 D) + s6 D * relTot (e6 D)) + 1 := by
    have e : s5 D = 8 * (lightG D + s7 D * relTot (e7 D) + s6 D * relTot (e6 D)) + 1 := rfl
    rw [e]; push_cast; ring
  have q34 := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg (s34 D))
  have q5 := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (s5 D))
  have q6 := mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg (s6 D))
  have q7 := mul_le_mul_of_nonneg_left hg (Int.natCast_nonneg (s7 D))
  have l0 : (0:ℤ) ≤ lightG D := Int.natCast_nonneg _
  have r5 : (0:ℤ) ≤ (s5 D : ℤ) * relTot (e5 D) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have r6 : (0:ℤ) ≤ (s6 D : ℤ) * relTot (e6 D) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have r7 : (0:ℤ) ≤ (s7 D : ℤ) * relTot (e7 D) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have r34 : (0:ℤ) ≤ (s34 D : ℤ) * relTot (e34 D) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · by_contra ha
    have ha' : 1 ≤ a := by omega
    have := mul_le_mul_of_nonneg_left ha' (Int.natCast_nonneg (s2 D))
    linarith
  · intro ha0
    subst ha0
    by_contra hb'
    have hb1 : 1 ≤ b := by omega
    have := mul_le_mul_of_nonneg_left hb1 (Int.natCast_nonneg (s34 D))
    simp only [mul_zero, zero_add] at h
    linarith
  · intro ha0 hb0
    subst ha0 hb0
    by_contra he'
    have he1 : 1 ≤ e := by omega
    have := mul_le_mul_of_nonneg_left he1 (Int.natCast_nonneg (s5 D))
    simp only [mul_zero, zero_add] at h
    linarith

theorem d_levels (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2) :
    sg c (vU κ) (vd κ) + sg c 0 (vd κ) ≤ 0 ∧
    (sg c (vU κ) (vd κ) + sg c 0 (vd κ) = 0 →
      8 * sg c (vy D κ 0) (vd κ) + 8 * sg c 1 (vd κ) + 2 * sg c (vz D (1 - κ) 0) (vd κ) + 2 * sg c 0 (vd κ) ≤ 0) ∧
    (sg c (vU κ) (vd κ) + sg c 0 (vd κ) = 0 →
      8 * sg c (vy D κ 0) (vd κ) + 8 * sg c 1 (vd κ) + 2 * sg c (vz D (1 - κ) 0) (vd κ) + 2 * sg c 0 (vd κ) = 0 →
      NT c (vd κ) (e5 D) ≤ 0) := by
  have hv : 2 ≤ vd κ ∧ vd κ < nV D := by unfold vd nV; omega
  have h := robust D c hc (vd κ) hv.1 hv.2
  rw [(bias_none D hW c hc.1 κ hκ).1, bDis_nil, lookW_low D hW _ (by unfold vd; omega) (by unfold vd; omega),
    NT_E, NT_e2_vd c κ hκ] at h
  have hb := (NT_abs c (vd κ) (e34 D)).1
  rw [NT_e34_vd D hW c κ hκ] at h hb
  exact scale_level D _ _ _ _ _ hb (NT_abs c (vd κ) (e5 D)).1 (NT_abs c (vd κ) (e6 D)).1 (NT_abs c (vd κ) (e7 D)).1
    (by push_cast at h; linarith)

end KL3

namespace KL3

theorem lem_4_4_21 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hy : BNet.blk c (vy D κ 1) = false) (hU : BNet.blk c (vU κ) = false) (hUb : BNet.blk c (vU (1 - κ)) = true) :
    BNet.blk c (vd κ) = true ∧ BNet.blk c (vd (1 - κ)) = false := by
  have h01 := hc.1
  constructor
  · cases hd : BNet.blk c (vd κ)
    · exfalso
      have cd := blk_f c h01 _ hd
      have hy0 := ((lem_4_4_6_8 D hW hS c hc κ hκ).2.2.2.2 1 (by omega) hy 0 (by omega)).1
      obtain ⟨l1, l2, -⟩ := d_levels D hW c hc κ hκ
      have ha : sg c (vU κ) (vd κ) + sg c 0 (vd κ) = 0 := by
        rw [sg_of_eq c _ _ ((blk_f c h01 _ hU).trans cd.symm), sg_of_ne c 0 _ (by rw [cd]; exact h01)]; ring
      have := l2 ha
      rw [sg_of_eq c _ _ ((blk_f c h01 _ hy0).trans cd.symm), sg_of_eq c 1 _ cd.symm, sg_of_ne c 0 _ (by rw [cd]; exact h01)] at this
      rcases sg_cases c (vz D (1 - κ) 0) (vd κ) with e | e <;> rw [e] at this <;> norm_num at this
    · rfl
  · cases hd : BNet.blk c (vd (1 - κ))
    · rfl
    · exfalso
      have cd := blk_t c _ hd
      have := (d_levels D hW c hc (1 - κ) (by omega)).1
      rw [sg_of_eq c _ _ ((blk_t c _ hUb).trans cd.symm), sg_of_eq c 0 _ cd.symm] at this
      norm_num at this

theorem lem_4_4_22 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hy : BNet.blk c (vy D κ 1) = false) (hUb : BNet.blk c (vU (1 - κ)) = false)
    (hyb : BNet.blk c (vy D (1 - κ) 1) = true) (hU : BNet.blk c (vU κ) = true)
    (hyb0 : BNet.blk c (vy D (1 - κ) 0) = true) : BNet.blk c (vd (1 - κ)) = false := by
  have h01 := hc.1
  cases hd : BNet.blk c (vd (1 - κ))
  · rfl
  · exfalso
    have cd := blk_t c _ hd
    have hz0 := ((lem_4_4_6_8 D hW hS c hc κ hκ).2.2.2.2 1 (by omega) hy 0 (by omega)).2
    obtain ⟨l1, l2, -⟩ := d_levels D hW c hc (1 - κ) (by omega)
    have ha : sg c (vU (1 - κ)) (vd (1 - κ)) + sg c 0 (vd (1 - κ)) = 0 := by
      rw [sg_of_ne c _ _ (by rw [blk_f c h01 _ hUb, cd]; exact Ne.symm h01), sg_of_eq c 0 _ cd.symm]; ring
    have := l2 ha
    rw [show 1 - (1 - κ) = κ by omega, sg_of_eq c _ _ ((blk_t c _ hyb0).trans cd.symm),
      sg_of_ne c 1 _ (by rw [cd]; exact Ne.symm h01), sg_of_eq c 0 _ cd.symm,
      sg_of_eq c _ _ ((blk_t c _ hz0).trans cd.symm)] at this
    norm_num at this

theorem b10_pos (D : NorCkt) : 0 < b10 D := by unfold b10; omega

theorem final_U (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hy : BNet.blk c (vy D κ 1) = false) (hyb : BNet.blk c (vy D (1 - κ) 1) = true)
    (hdb : BNet.blk c (vd (1 - κ)) = false) (hU : BNet.blk c (vU κ) = true) : BNet.blk c (vU (1 - κ)) = true := by
  have h01 := hc.1
  cases hUb : BNet.blk c (vU (1 - κ))
  · exfalso
    have cU := blk_f c h01 _ hUb
    have hv : 2 ≤ vU (1 - κ) ∧ vU (1 - κ) < nV D := by unfold vU nV; omega
    have hbias : (dissNet D).biasNbr c (vU (1 - κ)) = [(c 0, b10 D)] := by
      have hb := bias_10 D hW c h01
      rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
      · rw [hb.2]; simp only [Nat.sub_zero] at hyb; rw [hy, hyb]; split_ifs <;> rfl
      · rw [hb.1]; simp only [Nat.sub_self] at hyb; rw [hy, hyb]; split_ifs <;> rfl
    apply tie D c hc _ hv.1 hv.2 _ _ hbias (by rw [lookW_low D hW _ (by unfold vU; omega) (by unfold vU; omega)]; exact b10_pos D)
      _ (by rw [cU]; exact h01)
    rw [NT_vU D hW c (1 - κ) (by omega), show 1 - (1 - κ) = κ by omega,
      sg_of_ne c _ _ (by rw [blk_t c _ hU, cU]; exact h01), sg_of_eq c _ _ ((blk_f c h01 _ hdb).trans cU.symm)]
    norm_num
  · rfl

theorem lem_4_4_20 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hd : BNet.blk c (vd κ) = true) (hdb : BNet.blk c (vd (1 - κ)) = false) (hu : unnat9 D c κ = false) :
    BNet.blk c (vy D κ 1) = true := by
  have h01 := hc.1
  have cd := blk_t c _ hd
  have cdb := blk_f c h01 _ hdb
  have key : ∀ s ≤ D.N, BNet.blk c (vy D κ (2 * (D.N - s) + 1)) = true := by
    intro s
    induction s with
    | zero => intro _; rw [Nat.sub_zero]; exact blk_of_t c _ (top_black D hW c hc κ hκ hu)
    | succ s ih =>
      intro hs
      have hy := ih (by omega)
      set i := D.N - s with hi
      have hi1 : 1 ≤ i := by omega
      rw [show 2 * (D.N - (s + 1)) + 1 = 2 * i - 1 by omega]
      by_cases hg : gateOK D c κ i
      · cases hy' : BNet.blk c (vy D κ (2 * i - 1))
        · exfalso
          obtain ⟨-, h2⟩ := lem_4_4_16_19 D hW hS c hc κ hκ i hi1 (by omega) hy
          obtain ⟨-, -, -, hok, -⟩ := h2 hy'
          obtain ⟨-, -, -, hz, -⟩ := hok hg
          rw [hu] at hz
          have := (lem_4_4_9_15 D hW hS c hc κ hκ i hi1 (by omega)).1 hz
          rw [hy'] at this
          exact absurd this (by simp)
        · rfl
      · exact (bad_gate D hW hS c hc κ hκ i hi1 (by omega) cd cdb hy hg).elim
  have := key D.N le_rfl
  rwa [Nat.sub_self] at this

theorem lem_4_4_23 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (hy : BNet.blk c (vy D κ 1) = true) (hu : unnat9 D c κ = false) :
    BNet.blk c (vz D κ 1) = false ∧ BNet.blk c (vz D κ 0) = false ∧ BNet.blk c (vy D κ 0) = true := by
  have h01 := hc.1
  have z1 := nat_z1 D hW c hc κ hκ hu (blk_t c _ hy)
  have y0 := nat_y0 D hW c hc κ hκ hu z1
  have z0 := nat_z0 D hW c hc κ hκ hu y0
  exact ⟨blk_of_f c h01 _ z1, blk_of_f c h01 _ z0, blk_of_t c _ y0⟩

theorem main_20_25 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2,
      (BNet.blk c (vd κ) = true → BNet.blk c (vd (1 - κ)) = false → unnat9 D c κ = false →
        BNet.blk c (vy D κ 1) = true) ∧
      (BNet.blk c (vy D κ 1) = false → BNet.blk c (vU κ) = false → BNet.blk c (vU (1 - κ)) = true →
        BNet.blk c (vd κ) = true ∧ BNet.blk c (vd (1 - κ)) = false) ∧
      (BNet.blk c (vy D κ 1) = false → BNet.blk c (vU (1 - κ)) = false → BNet.blk c (vy D (1 - κ) 1) = true →
        BNet.blk c (vU κ) = true → BNet.blk c (vy D (1 - κ) 0) = true → BNet.blk c (vd (1 - κ)) = false) ∧
      (BNet.blk c (vy D κ 1) = true → unnat9 D c κ = false →
        BNet.blk c (vz D κ 1) = false ∧ BNet.blk c (vz D κ 0) = false ∧ BNet.blk c (vy D κ 0) = true) ∧
      (BNet.blk c (vd κ) = true → BNet.blk c (vd (1 - κ)) = false → unnat9 D c κ = false) ∧
      ((∀ i, 1 ≤ i → i ≤ 2 * D.m → BNet.blk c (vy D κ (2 * i - 1)) = true ∧
          BNet.blk c (vg D κ i 1) = !refBlk D c κ (D.inp i).1 ∧ BNet.blk c (vg D κ i 2) = !refBlk D c κ (D.inp i).2) →
        ∀ i, 1 ≤ i → i ≤ D.m → BNet.blk c (vu D κ i 14) = BNet.blk c (vg D κ i 0) ∧
          BNet.blk c (vu D κ i 16) = BNet.blk c (vg D κ (D.m + i) 0)) := by
  intro κ hκ
  refine ⟨fun hd hdb hu => lem_4_4_20 D hW hS c hc κ hκ hd hdb hu,
    fun hy hU hUb => lem_4_4_21 D hW hS c hc κ hκ hy hU hUb,
    fun hy hUb hyb hU hyb0 => lem_4_4_22 D hW hS c hc κ hκ hy hUb hyb hU hyb0,
    fun hy hu => lem_4_4_23 D hW c hc κ hκ hy hu,
    fun hd hdb => lem_4_4_24 D hW hS c hc κ hκ (blk_t c _ hd) (blk_f c hc.1 _ hdb),
    fun H => lem_4_4_25 D hW hS c hc κ hκ H⟩

end KL3

namespace KL3

theorem lsum_add (N : ℕ) (f g : ℕ → ℤ) :
    ((List.range N).map f).sum + ((List.range N).map g).sum = ((List.range N).map (fun t => f t + g t)).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ← ih]
    ring

theorem e5_at_vd (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ) (hκ : κ < 2) :
    NT c (vd κ) (e5 D) = 2 * sg c κ (vd κ) + ((List.range D.m).map (fun t => (4:ℤ) ^ (t + 1) *
      (sg c (vu D κ (t + 1) 14) (vd κ) + sg c (vu D (1 - κ) (t + 1) 16) (vd κ)))).sum := by
  have hN := hW.1
  rw [NT_e5']
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · rw [lsum_add]
    have : ∀ t < D.m, NT c (vd 0) (e5k D 0 t) + NT c (vd 0) (e5k D 1 t) =
        (4:ℤ) ^ (t + 1) * (sg c (vu D 0 (t + 1) 14) (vd 0) + sg c (vu D (1 - 0) (t + 1) 16) (vd 0)) := by
      intro t ht
      simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
      simp (disch := (first | omega | (simp only [vg, vu, vd, base]; omega))) only [if_neg, if_true]
      push_cast; ring
    rw [lsum_congr D.m _ _ this]
    simp only [NT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
    simp (disch := (first | omega | (simp only [vd]; omega))) only [if_neg, if_true]
    push_cast; ring
  · rw [lsum_add]
    have : ∀ t < D.m, NT c (vd 1) (e5k D 0 t) + NT c (vd 1) (e5k D 1 t) =
        (4:ℤ) ^ (t + 1) * (sg c (vu D 1 (t + 1) 14) (vd 1) + sg c (vu D (1 - 1) (t + 1) 16) (vd 1)) := by
      intro t ht
      simp only [NT, e5k, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
      simp (disch := (first | omega | (simp only [vg, vu, vd, base]; omega))) only [if_neg, if_true]
      push_cast; ring
    rw [lsum_congr D.m _ _ this]
    simp only [NT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nt]
    simp (disch := (first | omega | (simp only [vd]; omega))) only [if_neg, if_true]
    push_cast; ring

theorem bitsVal_append (l : List Bool) (b : Bool) :
    bitsVal (l ++ [b]) = bitsVal l + 2 ^ l.length * (if b then 1 else 0) := by
  induction l with
  | nil => simp [bitsVal]
  | cons a l ih =>
    simp only [bitsVal, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, pow_succ]; ring

theorem bitsVal_range (f : ℕ → Bool) (m : ℕ) :
    (bitsVal ((List.range m).map f) : ℤ) = ((List.range m).map (fun t => (2:ℤ) ^ t * (if f t then 1 else 0))).sum := by
  induction m with
  | zero => simp [bitsVal]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, bitsVal_append, List.length_map,
      List.length_range]
    push_cast
    rw [ih, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> simp

theorem sign_lemma (δ : ℕ → ℤ) (hδ : ∀ t, δ t = -1 ∨ δ t = 0 ∨ δ t = 1) (m : ℕ) :
    let A := ((List.range m).map (fun t => (4:ℤ) ^ (t + 1) * δ t)).sum
    let B := ((List.range m).map (fun t => (2:ℤ) ^ t * δ t)).sum
    (0 < B → 4 ≤ A) ∧ (B = 0 → A = 0) ∧ (B < 0 → A ≤ -4) ∧ 3 * A ≤ 4 ^ (m + 1) - 4 ∧ -(4 ^ (m + 1) - 4) ≤ 3 * A ∧
      B ≤ 2 ^ m - 1 ∧ -(2 ^ m - 1) ≤ B := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro A B
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
    have hA : A = ((List.range m).map (fun t => (4:ℤ) ^ (t + 1) * δ t)).sum + 4 ^ (m + 1) * δ m := by
      simp only [A, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    have hB : B = ((List.range m).map (fun t => (2:ℤ) ^ t * δ t)).sum + 2 ^ m * δ m := by
      simp only [B, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [hA, hB]
    set A0 := ((List.range m).map (fun t => (4:ℤ) ^ (t + 1) * δ t)).sum
    set B0 := ((List.range m).map (fun t => (2:ℤ) ^ t * δ t)).sum
    have p4 : (4:ℤ) ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by ring
    have p2 : (2:ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
    have q4 : (4:ℤ) ≤ 4 ^ (m + 1) := by
      calc (4:ℤ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q2 : (1:ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rcases hδ m with h | h | h <;> rw [h] <;> rw [p4, p2]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> linarith
    · simp only [mul_zero, add_zero]
      exact ⟨i1, i2, i3, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

theorem inX_getD (D : NorCkt) (c : ℕ → Bool) (κ k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (inX D c κ).getD (k - 1) false = BNet.blk c (vx D κ k) := by
  unfold inX
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp [show k - 1 + 1 = k by omega]

theorem gv_eval (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ)
    (hok : ∀ i, 1 ≤ i → i ≤ D.N → gateOK D c κ i) :
    ∀ f i, 1 ≤ i → i ≤ D.N → D.N + 1 ≤ f + i → D.gv (inX D c κ) f i = BNet.blk c (vg D κ i 0) := by
  intro f
  induction f with
  | zero => intro i hi hiN h; omega
  | succ f ih =>
    intro i hi hiN hf
    have hg := hok i hi hiN
    unfold gateOK refBlk at hg
    rw [hg]
    simp only [NorCkt.gv]
    by_cases hi' : i ≤ D.N - D.n
    · obtain ⟨a1, a2, a3, a4⟩ := hW.2.1 i hi hi'
      rw [if_pos a2, if_pos a4, ih _ (by omega) a2 (by omega), ih _ (by omega) a4 (by omega)]
      unfold vref
      rw [if_pos a2, if_pos a4]
    · have hk := hW.2.2 (i - (D.N - D.n)) (by omega) (by omega)
      rw [show D.N - D.n + (i - (D.N - D.n)) = i by omega] at hk
      rw [hk]
      simp only
      rw [if_neg (by omega), show D.N + (i - (D.N - D.n)) - D.N - 1 = (i - (D.N - D.n)) - 1 by omega,
        inX_getD D c κ _ (by omega) (by omega)]
      unfold vref
      rw [if_neg (by omega), show D.N + (i - (D.N - D.n)) - D.N = i - (D.N - D.n) by omega]

theorem val_eval (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (κ : ℕ)
    (hok : ∀ i, 1 ≤ i → i ≤ D.N → gateOK D c κ i) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    D.val (inX D c κ) i = BNet.blk c (vg D κ i 0) :=
  gv_eval D hW c κ hok (D.N + 1) i hi hiN (by omega)

theorem inX_len (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) : (inX D c κ).length = D.n := by simp [inX]

theorem sg_blk (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u v : ℕ) :
    sg c u v = (if BNet.blk c v = true then 1 else -1) * (2 * (if BNet.blk c u = true then 1 else 0) - 1) := by
  unfold sg BNet.blk
  revert h01; cases c u <;> cases c v <;> cases c 0 <;> cases c 1 <;> simp

theorem lsum_mul_left (N : ℕ) (k : ℤ) (f : ℕ → ℤ) :
    ((List.range N).map (fun t => k * f t)).sum = k * ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ih]
    ring

theorem nb_lam (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ)
    (hκ : κ < 2) (hok : ∀ i, 1 ≤ i → i ≤ D.N → gateOK D c κ i) (hd : BNet.blk c (vd κ) = false) :
    D.nb1 (inX D c κ) = lamX D c (1 - κ) := by
  have hN := hW.1
  obtain ⟨-, hnb, -⟩ := hS (inX D c κ) (inX_len D c κ)
  have h3 := (lem_4_4_6_8 D hW hS c hc κ hκ).2.2.1 hd
  have h43 := (lem_4_4_3 D hW hS c hc).2 κ hκ
  unfold NorCkt.nb1 lamX
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  unfold NorCkt.nb2 NorCkt.nb1 at hnb
  have e := (List.map_inj_left.mp hnb) t (List.mem_range.mpr ht)
  try simp only at e
  rw [val_eval D hW c κ hok _ (by omega) (by omega)] at e ⊢
  rw [val_eval D hW c κ hok _ (by omega) (by omega)] at e
  have a := h3 (t + 1) (by omega) (by omega)
    (by rw [show 2 * D.m + (t + 1) = 2 * D.m + 1 + t by omega, show 2 * D.m + D.n + (t + 1) = 2 * D.m + D.n + 1 + t by omega, e])
  have b := h43 (t + 1) (by omega) (by omega)
  rw [show 2 * D.m + (t + 1) = 2 * D.m + 1 + t by omega] at a
  revert a b
  cases BNet.blk c (vg D κ (2 * D.m + 1 + t) 0) <;> cases BNet.blk c (v7 D κ (t + 1) 3) <;>
    cases BNet.blk c (v7 D (1 - κ) (t + 1) 4) <;> simp

end KL3

namespace KL3

theorem blk0 (c : ℕ → Bool) : BNet.blk c 0 = true := by simp [BNet.blk]
theorem blk1 (c : ℕ → Bool) (h01 : c 0 ≠ c 1) : BNet.blk c 1 = false := blk_of_f c h01 1 rfl

theorem final_core (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c)
    (hY0 : BNet.blk c (vy D 0 1) = true) (hY1 : BNet.blk c (vy D 1 1) = true) :
    (D.value (inX D c 1) ≤ D.value (inX D c 0) → D.nb1 (inX D c 0) = inX D c 1) ∧
    (D.value (inX D c 0) < D.value (inX D c 1) → D.nb1 (inX D c 1) = inX D c 0) := by
  have h01 := hc.1
  have hN := hW.1
  have hY : ∀ κ < 2, BNet.blk c (vy D κ 1) = true := by
    intro κ hκ; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
    · exact hY0
    · exact hY1
  have hyall : ∀ κ < 2, ∀ j, 1 ≤ j → j ≤ 2 * D.N + 1 → BNet.blk c (vy D κ j) = true := by
    intro κ hκ j hj hjN
    cases h : BNet.blk c (vy D κ j)
    · have := ((lem_4_4_6_8 D hW hS c hc κ hκ).2.2.2.2 j hjN h 1 hj).1
      rw [hY κ hκ] at this; exact absurd this (by simp)
    · rfl
  have hok : ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N → gateOK D c κ i := fun κ hκ i hi hiN =>
    gate_ok_of_y D hW hS c hc κ i hκ hi hiN (hyall κ hκ (2 * i - 1) (by omega) (by omega))
  have hval := fun κ hκ => val_eval D hW c κ (hok κ hκ)
  obtain ⟨hneg0, -, -⟩ := hS (inX D c 0) (inX_len D c 0)
  obtain ⟨hneg1, -, -⟩ := hS (inX D c 1) (inX_len D c 1)
  have h25 : ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.m → BNet.blk c (vu D κ i 14) = BNet.blk c (vg D κ i 0) ∧
      BNet.blk c (vu D κ i 16) = BNet.blk c (vg D κ (D.m + i) 0) := fun κ hκ =>
    lem_4_4_25 D hW hS c hc κ hκ (fun i hi him =>
      ⟨hyall κ hκ (2 * i - 1) (by omega) (by omega),
       (lem_4_4_16_19 D hW hS c hc κ hκ i hi (by omega) (hyall κ hκ (2 * i + 1) (by omega) (by omega))).1.1,
       (lem_4_4_16_19 D hW hS c hc κ hκ i hi (by omega) (hyall κ hκ (2 * i + 1) (by omega) (by omega))).1.2⟩)

  have hcomp : ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.m →
      BNet.blk c (vg D κ (D.m + i) 0) = !BNet.blk c (vg D κ i 0) := by
    intro κ hκ i hi him
    rw [← hval κ hκ _ (by omega) (by omega), ← hval κ hκ _ (by omega) (by omega)]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
    · exact hneg0 i hi him
    · exact hneg1 i hi him
  set δ : ℕ → ℤ := fun t => (if BNet.blk c (vg D 0 (t + 1) 0) = true then 1 else 0) -
    (if BNet.blk c (vg D 1 (t + 1) 0) = true then 1 else 0) with hδ
  have hδr : ∀ t, δ t = -1 ∨ δ t = 0 ∨ δ t = 1 := by
    intro t; simp only [hδ]; split_ifs <;> simp
  set A := ((List.range D.m).map (fun t => (4:ℤ) ^ (t + 1) * δ t)).sum with hA
  set B := ((List.range D.m).map (fun t => (2:ℤ) ^ t * δ t)).sum with hB
  have SL := sign_lemma δ hδr D.m
  simp only at SL
  rw [← hA, ← hB] at SL
  have hval_eq : ∀ κ < 2, (D.value (inX D c κ) : ℤ) =
      ((List.range D.m).map (fun t => (2:ℤ) ^ t * (if BNet.blk c (vg D κ (t + 1) 0) = true then 1 else 0))).sum := by
    intro κ hκ
    unfold NorCkt.value
    rw [bitsVal_range]
    apply lsum_congr
    intro t ht
    rw [hval κ hκ (t + 1) (by omega) (by omega)]
  have hBv : (D.value (inX D c 0) : ℤ) - D.value (inX D c 1) = B := by
    rw [hval_eq 0 (by norm_num), hval_eq 1 (by norm_num), hB]
    have := lsum_add D.m (fun t => (2:ℤ) ^ t * (if BNet.blk c (vg D 0 (t + 1) 0) = true then 1 else 0))
      (fun t => -((2:ℤ) ^ t * (if BNet.blk c (vg D 1 (t + 1) 0) = true then 1 else 0)))
    have h2 := lsum_mul_left D.m (-1) (fun t => (2:ℤ) ^ t * (if BNet.blk c (vg D 1 (t + 1) 0) = true then 1 else 0))
    simp only [neg_one_mul] at h2
    rw [h2] at this
    rw [sub_eq_add_neg, this]
    apply lsum_congr
    intro t ht
    simp only [hδ]; ring

  have E0 : NT c (vd 0) (e5 D) = (if BNet.blk c (vd 0) = true then 1 else -1) * (2 + 2 * A) := by
    rw [e5_at_vd D hW c 0 (by norm_num)]
    rw [lsum_congr D.m _ (fun t => (if BNet.blk c (vd 0) = true then 1 else -1) * (2 * ((4:ℤ) ^ (t + 1) * δ t)))]
    · rw [lsum_mul_left, lsum_mul_left, ← hA, sg_blk c h01 0 (vd 0), blk0, if_pos rfl]; ring
    · intro t ht
      rw [sg_blk c h01 _ (vd 0), sg_blk c h01 _ (vd 0), (h25 0 (by norm_num) (t + 1) (by omega) (by omega)).1,
        show 1 - 0 = 1 by rfl, (h25 1 (by norm_num) (t + 1) (by omega) (by omega)).2,
        hcomp 1 (by norm_num) (t + 1) (by omega) (by omega)]
      simp only [hδ]
      cases BNet.blk c (vg D 0 (t + 1) 0) <;> cases BNet.blk c (vg D 1 (t + 1) 0) <;> cases BNet.blk c (vd 0) <;> simp <;> ring
  have E1 : NT c (vd 1) (e5 D) = (if BNet.blk c (vd 1) = true then 1 else -1) * (-2 - 2 * A) := by
    rw [e5_at_vd D hW c 1 (by norm_num)]
    rw [lsum_congr D.m _ (fun t => (if BNet.blk c (vd 1) = true then 1 else -1) * (-2 * ((4:ℤ) ^ (t + 1) * δ t)))]
    · rw [lsum_mul_left, lsum_mul_left, ← hA, sg_blk c h01 1 (vd 1), blk1 c h01]; simp only [Bool.false_eq_true, if_false]; ring
    · intro t ht
      rw [sg_blk c h01 _ (vd 1), sg_blk c h01 _ (vd 1), (h25 1 (by norm_num) (t + 1) (by omega) (by omega)).1,
        show 1 - 1 = 0 by rfl, (h25 0 (by norm_num) (t + 1) (by omega) (by omega)).2,
        hcomp 0 (by norm_num) (t + 1) (by omega) (by omega)]
      simp only [hδ]
      cases BNet.blk c (vg D 0 (t + 1) 0) <;> cases BNet.blk c (vg D 1 (t + 1) 0) <;> cases BNet.blk c (vd 1) <;> simp <;> ring
  have hU := (lem_4_4_3 D hW hS c hc).1
  have L0 := d_levels D hW c hc 0 (by norm_num)
  have L1 := d_levels D hW c hc 1 (by norm_num)
  simp only [show 1 - 0 = 1 by rfl, show 1 - 1 = 0 by rfl] at L0 L1
  have y00 := final_y0' D hW c hc 0 (by norm_num) (blk_t c _ hY0)
  have y10 := final_y0' D hW c hc 1 (by norm_num) (blk_t c _ hY1)
  have hb10 := bias_10 D hW c h01
  rw [hY0, hY1] at hb10
  have hvU : ∀ κ < 2, 2 ≤ vU κ ∧ vU κ < nV D := fun κ hκ => by unfold vU nV; omega
  have lU : ∀ κ < 2, (dissNet D).lookW (vU κ) < b10 D := fun κ hκ => by
    rw [lookW_low D hW _ (by unfold vU; omega) (by unfold vU; omega)]; exact b10_pos D

  have dblk : ∀ κ < 2, BNet.blk c (vU κ) = true → BNet.blk c (vd κ) = false := by
    intro κ hκ hUk
    cases hd : BNet.blk c (vd κ)
    · rfl
    · exfalso
      have := (d_levels D hW c hc κ hκ).1
      rw [sg_of_eq c _ _ ((blk_t c _ hUk).trans (blk_t c _ hd).symm), sg_of_eq c 0 _ (blk_t c _ hd).symm] at this
      norm_num at this
  constructor
  · intro hle
    have hBn : 0 ≤ B := by rw [← hBv]; push_cast; linarith [(by exact_mod_cast hle : (D.value (inX D c 1) : ℤ) ≤ D.value (inX D c 0))]
    have hA0 : 0 ≤ A := by
      rcases lt_or_eq_of_le hBn with h | h
      · linarith [SL.1 h]
      · rw [SL.2.1 h.symm]
    have hu0 : unnat9 D c 0 = false := by
      unfold unnat9; simp only [if_true]; rw [decide_eq_false (by omega)]; rfl
    simp only [if_pos hle] at hb10

    have hU1 : BNet.blk c (vU 1) = false := by
      cases hU1 : BNet.blk c (vU 1)
      · rfl
      · exfalso
        have hd1 := dblk 1 (by norm_num) hU1
        have hU0 : BNet.blk c (vU 0) = false := by
          cases h : BNet.blk c (vU 0)
          · rfl
          · exact absurd (h.trans hU1.symm) hU
        have hd0 : BNet.blk c (vd 0) = true := by
          cases hd0 : BNet.blk c (vd 0)
          · exfalso
            apply tie D c hc _ (hvU 0 (by norm_num)).1 (hvU 0 (by norm_num)).2 _ _ hb10.1 (lU 0 (by norm_num)) _
              (by rw [rawCol_t, blk_f c h01 _ hU0]; exact h01)
            rw [NT_vU D hW c 0 (by norm_num), show 1 - 0 = 1 by rfl,
              sg_of_ne c _ _ (by rw [blk_t c _ hU1, blk_f c h01 _ hU0]; exact h01),
              sg_of_eq c _ _ ((blk_f c h01 _ hd0).trans (blk_f c h01 _ hU0).symm)]
            norm_num
          · rfl
        have cd0 := blk_t c _ hd0
        have ha : sg c (vU 0) (vd 0) + sg c 0 (vd 0) = 0 := by
          rw [sg_of_ne c _ _ (by rw [blk_f c h01 _ hU0, cd0]; exact Ne.symm h01), sg_of_eq c 0 _ cd0.symm]; ring
        have hb := L0.2.1 ha
        rw [sg_of_eq c _ _ (y00.trans cd0.symm), sg_of_ne c 1 _ (by rw [cd0]; exact Ne.symm h01),
          sg_of_eq c 0 _ cd0.symm] at hb
        have hz : sg c (vz D 1 0) (vd 0) = -1 := by
          rcases sg_cases c (vz D 1 0) (vd 0) with e | e
          · rw [e] at hb; norm_num at hb
          · exact e
        have := L0.2.2 ha (by rw [sg_of_eq c _ _ (y00.trans cd0.symm), sg_of_ne c 1 _ (by rw [cd0]; exact Ne.symm h01),
          sg_of_eq c 0 _ cd0.symm, hz]; ring)
        rw [E0, if_pos hd0] at this
        linarith
    have hU0 : BNet.blk c (vU 0) = true := by
      cases h : BNet.blk c (vU 0)
      · exact absurd (h.trans hU1.symm) hU
      · rfl
    have hd0 := dblk 0 (by norm_num) hU0
    have hd1 : BNet.blk c (vd 1) = true := by
      cases hd1 : BNet.blk c (vd 1)
      · exfalso
        have cd1 := blk_f c h01 _ hd1
        have ha : sg c (vU 1) (vd 1) + sg c 0 (vd 1) = 0 := by
          rw [sg_of_eq c _ _ ((blk_f c h01 _ hU1).trans cd1.symm), sg_of_ne c 0 _ (by rw [cd1]; exact h01)]; ring
        have z00 := (lem_4_4_23 D hW c hc 0 (by norm_num) hY0 hu0).2.1
        have := L1.2.2 ha (by
          rw [sg_of_ne c _ _ (by rw [y10, cd1]; exact h01), sg_of_eq c 1 _ cd1.symm,
            sg_of_eq c _ _ ((blk_f c h01 _ z00).trans cd1.symm), sg_of_ne c 0 _ (by rw [cd1]; exact h01)]; ring)
        rw [E1, if_neg (by rw [hd1]; simp)] at this
        linarith
      · rfl
    have hu1 := lem_4_4_24 D hW hS c hc 1 (by norm_num) (blk_t c _ hd1) (blk_f c h01 _ hd0)
    have hnb := nb_lam D hW hS c hc 0 (by norm_num) (hok 0 (by norm_num)) hd0
    simp only [show 1 - 0 = 1 by rfl] at hnb
    unfold unnat9 at hu1
    simp only [show (1:ℕ) ≠ 0 by omega, if_false, decide_eq_true hle, Bool.true_and, hnb, beq_self_eq_true] at hu1
    rw [hnb]
    simpa using hu1
  · intro hlt
    have hBn : B < 0 := by rw [← hBv]; push_cast; linarith [(by exact_mod_cast hlt : (D.value (inX D c 0) : ℤ) < D.value (inX D c 1))]
    have hA0 : A ≤ -4 := SL.2.2.1 hBn
    have hu1 : unnat9 D c 1 = false := by
      unfold unnat9; simp only [show (1:ℕ) ≠ 0 by omega, if_false]; rw [decide_eq_false (by omega)]; rfl
    simp only [if_neg (show ¬ (D.value (inX D c 1) ≤ D.value (inX D c 0)) by omega)] at hb10
    have hU0 : BNet.blk c (vU 0) = false := by
      cases hU0 : BNet.blk c (vU 0)
      · rfl
      · exfalso
        have hd0 := dblk 0 (by norm_num) hU0
        have hU1 : BNet.blk c (vU 1) = false := by
          cases h : BNet.blk c (vU 1)
          · rfl
          · exact absurd (hU0.trans h.symm) hU
        have hd1 : BNet.blk c (vd 1) = true := by
          cases hd1 : BNet.blk c (vd 1)
          · exfalso
            apply tie D c hc _ (hvU 1 (by norm_num)).1 (hvU 1 (by norm_num)).2 _ _ hb10.2 (lU 1 (by norm_num)) _
              (by rw [rawCol_t, blk_f c h01 _ hU1]; exact h01)
            rw [NT_vU D hW c 1 (by norm_num), show 1 - 1 = 0 by rfl,
              sg_of_ne c _ _ (by rw [blk_t c _ hU0, blk_f c h01 _ hU1]; exact h01),
              sg_of_eq c _ _ ((blk_f c h01 _ hd1).trans (blk_f c h01 _ hU1).symm)]
            norm_num
          · rfl
        have cd1 := blk_t c _ hd1
        have ha : sg c (vU 1) (vd 1) + sg c 0 (vd 1) = 0 := by
          rw [sg_of_ne c _ _ (by rw [blk_f c h01 _ hU1, cd1]; exact Ne.symm h01), sg_of_eq c 0 _ cd1.symm]; ring
        have hb := L1.2.1 ha
        rw [sg_of_eq c _ _ (y10.trans cd1.symm), sg_of_ne c 1 _ (by rw [cd1]; exact Ne.symm h01),
          sg_of_eq c 0 _ cd1.symm] at hb
        have hz : sg c (vz D 0 0) (vd 1) = -1 := by
          rcases sg_cases c (vz D 0 0) (vd 1) with e | e
          · rw [e] at hb; norm_num at hb
          · exact e
        have := L1.2.2 ha (by rw [sg_of_eq c _ _ (y10.trans cd1.symm), sg_of_ne c 1 _ (by rw [cd1]; exact Ne.symm h01),
          sg_of_eq c 0 _ cd1.symm, hz]; ring)
        rw [E1, if_pos hd1] at this
        linarith
    have hU1 : BNet.blk c (vU 1) = true := by
      cases h : BNet.blk c (vU 1)
      · exact absurd (hU0.trans h.symm) hU
      · rfl
    have hd1 := dblk 1 (by norm_num) hU1
    have hd0 : BNet.blk c (vd 0) = true := by
      cases hd0 : BNet.blk c (vd 0)
      · exfalso
        have cd0 := blk_f c h01 _ hd0
        have ha : sg c (vU 0) (vd 0) + sg c 0 (vd 0) = 0 := by
          rw [sg_of_eq c _ _ ((blk_f c h01 _ hU0).trans cd0.symm), sg_of_ne c 0 _ (by rw [cd0]; exact h01)]; ring
        have z10 := (lem_4_4_23 D hW c hc 1 (by norm_num) hY1 hu1).2.1
        have := L0.2.2 ha (by
          rw [sg_of_ne c _ _ (by rw [y00, cd0]; exact h01), sg_of_eq c 1 _ cd0.symm,
            sg_of_eq c _ _ ((blk_f c h01 _ z10).trans cd0.symm), sg_of_ne c 0 _ (by rw [cd0]; exact h01)]; ring)
        rw [E0, if_neg (by rw [hd0]; simp)] at this
        linarith
      · rfl
    have hu0 := lem_4_4_24 D hW hS c hc 0 (by norm_num) (blk_t c _ hd0) (blk_f c h01 _ hd1)
    have hnb := nb_lam D hW hS c hc 1 (by norm_num) (hok 1 (by norm_num)) hd1
    simp only [show 1 - 1 = 0 by rfl] at hnb
    unfold unnat9 at hu0
    simp only [if_true, decide_eq_true hlt, Bool.true_and, hnb, beq_self_eq_true] at hu0
    rw [hnb]
    simpa using hu0

end KL3

namespace KL3

theorem main_final (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    (∀ κ < 2, BNet.blk c (vy D κ 1) = true → BNet.blk c (vy D κ 0) = true) ∧
      (∀ κ < 2, BNet.blk c (vy D κ 1) = false → BNet.blk c (vy D (1 - κ) 1) = true →
        BNet.blk c (vd (1 - κ)) = false → BNet.blk c (vU κ) = true → BNet.blk c (vU (1 - κ)) = true) ∧
      (BNet.blk c (vy D 0 1) = true → BNet.blk c (vy D 1 1) = true →
        D.value (inX D c 0) = D.value (inX D c 1)) ∧
      (BNet.blk c (vy D 0 1) = true → BNet.blk c (vy D 1 1) = true →
        D.value (inX D c 0) = D.value (inX D c 1) → D.nb1 (inX D c 0) = inX D c 1) := by
  refine ⟨fun κ hκ hy => blk_of_t c _ (final_y0' D hW c hc κ hκ (blk_t c _ hy)),
    fun κ hκ hy hyb hdb hU => final_U D hW hS c hc κ hκ hy hyb hdb hU, fun hY0 hY1 => ?_,
    fun hY0 hY1 heq => (final_core D hW hS c hc hY0 hY1).1 (le_of_eq heq.symm)⟩
  obtain ⟨c1, c2⟩ := final_core D hW hS c hc hY0 hY1
  rcases lt_trichotomy (D.value (inX D c 0)) (D.value (inX D c 1)) with h | h | h
  · exfalso
    have hnb := c2 h
    obtain ⟨-, -, hopt⟩ := hS (inX D c 1) (inX_len D c 1)
    rcases hopt with ⟨e, -⟩ | ⟨j, hj, e, hlt⟩
    · rw [hnb] at e; rw [e] at h; exact lt_irrefl _ h
    · rw [hnb] at e; rw [← e] at hlt; omega
  · exact h
  · exfalso
    have hnb := c1 (le_of_lt h)
    obtain ⟨-, -, hopt⟩ := hS (inX D c 0) (inX_len D c 0)
    rcases hopt with ⟨e, -⟩ | ⟨j, hj, e, hlt⟩
    · rw [hnb] at e; rw [e] at h; exact lt_irrefl _ h
    · rw [hnb] at e; rw [← e] at hlt; omega

end KL3

theorem solution (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    (∀ κ < 2, BNet.blk c (vy D κ 1) = true → BNet.blk c (vy D κ 0) = true) ∧
      (∀ κ < 2, BNet.blk c (vy D κ 1) = false → BNet.blk c (vy D (1 - κ) 1) = true →
        BNet.blk c (vd (1 - κ)) = false → BNet.blk c (vU κ) = true → BNet.blk c (vU (1 - κ)) = true) ∧
      (BNet.blk c (vy D 0 1) = true → BNet.blk c (vy D 1 1) = true →
        D.value (inX D c 0) = D.value (inX D c 1)) ∧
      (BNet.blk c (vy D 0 1) = true → BNet.blk c (vy D 1 1) = true →
        D.value (inX D c 0) = D.value (inX D c 1) → D.nb1 (inX D c 0) = inX D c 1) :=
  KL3.main_final D hW hS c hc
