-- Prove2me | solution 1 for AHU.Hierarchy.lemma_11_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:18:29.565405+00:00
-- url     : https://prove2.me/submissions/26d2d826-d86a-4ec1-8ffe-ccfbec1214b0

import Mathlib
import Definitions.hex_e3.hex_d0.Def_AHU_Hierarchy_ERegex

namespace M116
open AHU.Hierarchy

def F (j : ℕ) (w : List ℕ) : List ℕ := (w.filter (fun c => decide (j ≤ c))).map (· - j)

lemma F_append (j : ℕ) (a b : List ℕ) : F j (a ++ b) = F j a ++ F j b := by
  simp [F, List.filter_append]

lemma F_zero (w : List ℕ) : F 0 w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [F] at *

lemma F_succ (j : ℕ) (w : List ℕ) : F (j+1) w = F j (F 1 w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold F at *
    by_cases h : j + 1 ≤ a
    · have h1 : 1 ≤ a := by omega
      have h2 : j ≤ a - 1 := by omega
      rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_pos (by simpa using h1)]
      simp only [List.map_cons]
      rw [List.filter_cons_of_pos (by simpa using h2)]
      simp only [List.map_cons]
      rw [ih]
      congr 1; omega
    · by_cases h1 : 1 ≤ a
      · have h2 : ¬ j ≤ a - 1 := by omega
        rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h1),
          List.map_cons, List.filter_cons_of_neg (by simpa using h2), ih]
      · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_neg (by simpa using h1), ih]

def fA (c : ℕ) : List ℕ := [0, c+1]
def fB (c : ℕ) : List ℕ := [c+1, 0]

def AP (P Q : ℕ → Prop) : List ℕ → Prop
  | [] => True
  | [_] => False
  | x :: y :: t => P x ∧ Q y ∧ AP P Q t

def Alt (w : List ℕ) : Prop := AP (· = 0) (0 < ·) w ∨ AP (0 < ·) (· = 0) w

lemma AP_A (v : List ℕ) : AP (· = 0) (0 < ·) (v.flatMap fA) := by
  induction v with
  | nil => simp [AP]
  | cons a v ih => simp [fA, AP] at *; exact ih

lemma AP_B (v : List ℕ) : AP (0 < ·) (· = 0) (v.flatMap fB) := by
  induction v with
  | nil => simp [AP]
  | cons a v ih => simp [fB, AP] at *; exact ih

lemma F1_A (v : List ℕ) : F 1 (v.flatMap fA) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [fA, F] at *; exact ih

lemma F1_B (v : List ℕ) : F 1 (v.flatMap fB) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [fB, F] at *; exact ih

lemma AP_A_eq : ∀ w : List ℕ, AP (· = 0) (0 < ·) w → w = (F 1 w).flatMap fA
  | [] => by simp [F]
  | [_] => by simp [AP]
  | x :: y :: t => by
    intro ⟨hx, hy, ht⟩
    have := AP_A_eq t ht
    simp only at hx hy
    subst hx
    have h1 : 1 ≤ y := hy
    simp [F, fA, h1] at *
    first | exact this | exact ⟨by omega, this⟩

lemma AP_B_eq : ∀ w : List ℕ, AP (0 < ·) (· = 0) w → w = (F 1 w).flatMap fB
  | [] => by simp [F]
  | [_] => by simp [AP]
  | x :: y :: t => by
    intro ⟨hx, hy, ht⟩
    have := AP_B_eq t ht
    simp only at hx hy
    subst hy
    have h1 : 1 ≤ x := hx
    simp [F, fB, h1] at *
    first | exact this | exact ⟨by omega, this⟩

lemma AB_shift (v : List ℕ) : v.flatMap fA ++ [0] = 0 :: v.flatMap fB := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [fA, fB, ih]

lemma rot_hom {α β : Type} (h : List α → List β) (hh : ∀ a b, h (a ++ b) = h a ++ h b)
    {l l' : List α} (hr : l ~r l') : h l ~r h l' := by
  obtain ⟨n, rfl⟩ := hr
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l]
  rw [hh, hh]
  exact List.isRotated_append

lemma CYCLE_iff {α : Type} (x w : List α) : w ∈ CYCLE x ↔ x ~r w := by
  constructor
  · rintro ⟨y, z, rfl, rfl⟩
    exact List.isRotated_append
  · rintro ⟨n, rfl⟩
    refine ⟨x.take (n % x.length), x.drop (n % x.length), (List.take_append_drop _ _).symm, ?_⟩
    exact List.rotate_eq_drop_append_take_mod

lemma Alt_rot1 (z : List ℕ) (hz : Alt z) : Alt (z.rotate 1) := by
  rcases hz with h | h
  · rw [AP_A_eq z h]
    rcases F 1 z with _ | ⟨a, v⟩
    · simp [AP, Alt]
    · right
      have : (List.flatMap fA (a :: v)).rotate 1 = List.flatMap fB (a :: v) := by
        simp only [List.flatMap_cons, fA, fB]
        rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
        simp only [List.cons_append, List.nil_append]
        rw [AB_shift]
      rw [this]; exact AP_B _
  · rw [AP_B_eq z h]
    rcases F 1 z with _ | ⟨a, v⟩
    · simp [AP, Alt]
    · left
      have : (List.flatMap fB (a :: v)).rotate 1 = List.flatMap fA (v ++ [a]) := by
        simp only [List.flatMap_cons, fA, fB, List.flatMap_append, List.flatMap_nil]
        rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
        simp only [List.cons_append, List.nil_append, List.append_nil]
        rw [show [0, a+1] = [0] ++ [a+1] from rfl, ← List.append_assoc, AB_shift]
        rfl
      rw [this]; exact AP_A _

lemma Alt_rot (z : List ℕ) (hz : Alt z) : ∀ n, Alt (z.rotate n)
  | 0 => by simpa using hz
  | n+1 => by
    rw [← List.rotate_rotate]
    exact Alt_rot1 _ (Alt_rot z hz n)

lemma KL (u w : List ℕ) : (u.flatMap fA ~r w) ↔ Alt w ∧ (u ~r F 1 w) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨n, rfl⟩ := h
      exact Alt_rot _ (Or.inl (AP_A u)) n
    · have := rot_hom (F 1) (F_append 1) h
      rwa [F1_A] at this
  · rintro ⟨hw, hr⟩
    have h1 : u.flatMap fA ~r (F 1 w).flatMap fA :=
      rot_hom (fun l => l.flatMap fA) (fun a b => List.flatMap_append) hr
    rcases hw with h | h
    · rw [AP_A_eq w h]; exact h1
    · rw [AP_B_eq w h]
      refine h1.trans ?_
      rcases F 1 w with _ | ⟨a, v⟩
      · simp
      · refine ⟨1, ?_⟩
        simp only [List.flatMap_cons, fA, fB]
        rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
        simp only [List.cons_append, List.nil_append]
        rw [AB_shift]

def u : ℕ → List ℕ
  | 0 => [0]
  | K+1 => (u K).flatMap fA

theorem T (K : ℕ) : ∀ w : List ℕ, (u K ~r w) ↔ (∀ j < K, Alt (F j w)) ∧ F K w = [0] := by
  induction K with
  | zero =>
    intro w
    simp only [u, F_zero, List.isRotated_singleton_iff']
    simp [eq_comm]
  | succ K ih =>
    intro w
    simp only [u]
    rw [KL, ih, F_succ K w]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, h2⟩
      intro j hj
      rcases j with _ | j
      · rwa [F_zero]
      · rw [F_succ j w]; exact h1 j (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa [F_zero] using h1 0 (by omega), ?_, h2⟩
      intro j hj
      rw [← F_succ j w]; exact h1 (j+1) (by omega)

lemma u_shape (K : ℕ) : ∃ r : List ℕ, u K = r ++ [K] ∧ ∀ a ∈ r, a < K := by
  induction K with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ K ih =>
    obtain ⟨r, hr, hlt⟩ := ih
    refine ⟨r.flatMap fA ++ [0], ?_, ?_⟩
    · simp [u, hr, fA]
    · intro a ha
      simp [fA] at ha
      rcases ha with ⟨b, hb, h⟩ | h
      · have := hlt b hb; omega
      · omega

lemma u_length (K : ℕ) : (u K).length = 2 ^ K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [u, fA, List.length_flatMap, ih, pow_succ]


section R
open ERegex
variable {n : ℕ}

def V (w : List (Fin n)) : List ℕ := w.map Fin.val

def sumC (s : List (Fin n)) : ERegex (Fin n) := s.foldr (fun c R => plus (char c) R) zero

variable (Sig : Set (Fin n))

lemma sumC_denote (s : List (Fin n)) (w : List (Fin n)) :
    w ∈ (sumC s).denote Sig ↔ ∃ c ∈ s, w = [c] := by
  induction s with
  | nil => simp [sumC, denote]
  | cons a s ih =>
    simp only [sumC, List.foldr_cons, denote, Set.mem_union, Set.mem_singleton_iff] at *
    rw [ih]; simp [eq_comm]

lemma sumC_size (s : List (Fin n)) : (sumC s).size = 2 * s.length + 1 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [sumC, List.foldr_cons, size] at *; rw [ih]; simp only [List.length_cons]; ring

lemma sumC_semi (s : List (Fin n)) : (sumC s).IsSemiextended := by
  induction s with
  | nil => trivial
  | cons a s ih => exact ⟨trivial, ih⟩

lemma star_sumC_denote (s : List (Fin n)) (w : List (Fin n)) :
    w ∈ (star (sumC s)).denote Sig ↔ ∀ c ∈ w, c ∈ s := by
  simp only [denote, starSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨L, hL, rfl⟩ c hc
    rw [List.mem_flatten] at hc
    obtain ⟨b, hb, hcb⟩ := hc
    obtain ⟨d, hd, rfl⟩ := (sumC_denote Sig s b).1 (hL b hb)
    simp at hcb; subst hcb; exact hd
  · intro h
    refine ⟨w.map (fun c => [c]), ?_, ?_⟩
    · intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact (sumC_denote Sig s _).2 ⟨c, h c hc, rfl⟩
    · induction w with
      | nil => rfl
      | cons a w ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append]; exact congrArg _ (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

def lo (n j : ℕ) : List (Fin n) := (List.finRange n).filter (fun c => decide (c.val < j))

lemma mem_lo (j : ℕ) (c : Fin n) : c ∈ lo n j ↔ c.val < j := by simp [lo]

lemma F_V_cons (j : ℕ) (c : Fin n) (w : List (Fin n)) :
    F j (V (c :: w)) = if j ≤ c.val then (c.val - j) :: F j (V w) else F j (V w) := by
  by_cases h : j ≤ c.val <;> simp [F, V, h, List.filter_cons]

lemma F_V_append (j : ℕ) (a b : List (Fin n)) : F j (V (a ++ b)) = F j (V a) ++ F j (V b) := by
  simp [V, F_append]

lemma F_V_nil_iff (j : ℕ) (w : List (Fin n)) : F j (V w) = [] ↔ ∀ c ∈ w, c.val < j := by
  induction w with
  | nil => simp [F, V]
  | cons a w ih =>
    rw [F_V_cons]
    by_cases h : j ≤ a.val
    · simp [h]
    · simp [h, ih]; omega

lemma split (j : ℕ) (w : List (Fin n)) (y : ℕ) (t : List ℕ) (h : F j (V w) = y :: t) :
    ∃ l1 c w1, w = l1 ++ c :: w1 ∧ (∀ x ∈ l1, x.val < j) ∧ j ≤ c.val ∧ c.val - j = y ∧
      F j (V w1) = t := by
  induction w with
  | nil => simp [F, V] at h
  | cons a w ih =>
    rw [F_V_cons] at h
    by_cases ha : j ≤ a.val
    · rw [if_pos ha] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      exact ⟨[], a, w, rfl, by simp, ha, h1, h2⟩
    · rw [if_neg ha] at h
      obtain ⟨l1, c, w1, rfl, hl, hc, hy, ht⟩ := ih h
      refine ⟨a :: l1, c, w1, rfl, ?_, hc, hy, ht⟩
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · omega
      · exact hl x hx

def G (j : ℕ) (s t : List (Fin n)) : ERegex (Fin n) :=
  comp (star (comp (comp (comp (star (sumC (lo n j))) (sumC s)) (star (sumC (lo n j)))) (sumC t)))
    (star (sumC (lo n j)))

lemma G_denote (j : ℕ) (s t : List (Fin n)) (P Q : ℕ → Prop)
    (hs : ∀ c, c ∈ s ↔ j ≤ c.val ∧ P (c.val - j)) (ht : ∀ c, c ∈ t ↔ j ≤ c.val ∧ Q (c.val - j))
    (w : List (Fin n)) : w ∈ (G j s t).denote Sig ↔ AP P Q (F j (V w)) := by
  have hlo : ∀ l : List (Fin n), l ∈ (star (sumC (lo n j))).denote Sig ↔ F j (V l) = [] := by
    intro l
    rw [star_sumC_denote, F_V_nil_iff]
    simp [mem_lo]
  constructor
  · simp only [G, denote, concatSet, starSet, Set.mem_setOf_eq]
    rintro ⟨_, ⟨L, hL, rfl⟩, l, hl, rfl⟩
    rw [F_V_append, (hlo l).1 hl, List.append_nil]
    clear hl
    induction L with
    | nil => simp [F, V, AP]
    | cons b L ih =>
      simp only [List.flatten_cons, F_V_append]
      obtain ⟨_, ⟨_, ⟨l1, hl1, c, hc, rfl⟩, l2, hl2, rfl⟩, d, hd, rfl⟩ := hL b (by simp)
      rw [sumC_denote] at hc hd
      obtain ⟨c, hc, rfl⟩ := hc
      obtain ⟨d, hd, rfl⟩ := hd
      rw [hs] at hc; rw [ht] at hd
      simp only [F_V_append, (hlo l1).1 hl1, (hlo l2).1 hl2, F_V_cons, if_pos hc.1, if_pos hd.1]
      simp only [F, V, List.map_nil, List.filter_nil, List.nil_append, List.cons_append]
      exact ⟨hc.2, hd.2, ih (fun b hb => hL b (by simp [hb]))⟩
  · intro h
    suffices H : ∀ z, AP P Q z → ∀ w : List (Fin n), F j (V w) = z → w ∈ (G j s t).denote Sig from
      H _ h w rfl
    intro z
    induction z using List.twoStepInduction with  -- may not exist
    | nil =>
      intro _ w hw
      exact ⟨[], ⟨[], by simp, rfl⟩, w, (hlo w).2 hw, rfl⟩
    | singleton x => intro h; exact h.elim
    | cons_cons x y z ih _ =>
      rintro ⟨hx, hy, hz⟩ w hw
      obtain ⟨l1, c, w1, rfl, hl1, hc, hcx, hw1⟩ := split j w x (y :: z) hw
      obtain ⟨l2, d, w2, rfl, hl2, hd, hdy, hw2⟩ := split j w1 y z hw1
      obtain ⟨_, ⟨L, hL, rfl⟩, l, hl, hw2'⟩ := ih hz w2 hw2
      refine ⟨(l1 ++ [c] ++ l2 ++ [d] ++ L.flatten), ⟨(l1 ++ [c] ++ l2 ++ [d]) :: L, ?_, by simp⟩, l, hl,
        by rw [hw2']; simp⟩
      intro b hb
      simp at hb
      rcases hb with rfl | hb
      · refine ⟨l1 ++ [c] ++ l2, ⟨l1 ++ [c], ⟨l1, ?_, [c], ?_, rfl⟩, l2, ?_, rfl⟩, [d], ?_, by simp⟩
        · rw [hlo, F_V_nil_iff]; exact hl1
        · rw [sumC_denote]; exact ⟨c, (hs c).2 ⟨hc, by rw [hcx]; exact hx⟩, rfl⟩
        · rw [hlo, F_V_nil_iff]; exact hl2
        · rw [sumC_denote]; exact ⟨d, (ht d).2 ⟨hd, by rw [hdy]; exact hy⟩, rfl⟩
      · exact hL b hb


def zl (n j : ℕ) : List (Fin n) := (List.finRange n).filter (fun c => decide (j ≤ c.val ∧ c.val - j = 0))
def pl (n j : ℕ) : List (Fin n) := (List.finRange n).filter (fun c => decide (j ≤ c.val ∧ 0 < c.val - j))

def D (n j : ℕ) : ERegex (Fin n) := plus (G j (zl n j) (pl n j)) (G j (pl n j) (zl n j))

lemma D_denote (j : ℕ) (w : List (Fin n)) : w ∈ (D n j).denote Sig ↔ Alt (F j (V w)) := by
  simp only [D, denote, Set.mem_union, Alt]
  rw [G_denote Sig j _ _ (· = 0) (0 < ·) (by intro c; simp [zl]) (by intro c; simp [pl]),
    G_denote Sig j _ _ (0 < ·) (· = 0) (by intro c; simp [pl]) (by intro c; simp [zl])]

def E (K : ℕ) : ERegex (Fin (K+1)) :=
  comp (comp (star (sumC (lo (K+1) K))) (sumC [Fin.last K])) (star (sumC (lo (K+1) K)))

lemma E_denote (K : ℕ) (Sig : Set (Fin (K+1))) (w : List (Fin (K+1))) :
    w ∈ (E K).denote Sig ↔ F K (V w) = [0] := by
  have hlo : ∀ l : List (Fin (K+1)), l ∈ (star (sumC (lo (K+1) K))).denote Sig ↔ F K (V l) = [] := by
    intro l
    rw [star_sumC_denote, F_V_nil_iff]
    simp [mem_lo]
  constructor
  · simp only [E, denote, concatSet, Set.mem_setOf_eq]
    rintro ⟨_, ⟨l1, hl1, c, hc, rfl⟩, l2, hl2, rfl⟩
    rw [sumC_denote] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    simp at hc; subst hc
    rw [F_V_append, F_V_append, (hlo l1).1 hl1, (hlo l2).1 hl2]
    simp [F, V]
  · intro h
    obtain ⟨l1, c, w1, rfl, hl1, hc, hcx, hw1⟩ := split K w 0 [] h
    have hcl : c = Fin.last K := by ext; simp; omega
    refine ⟨l1 ++ [c], ⟨l1, ?_, [c], ?_, rfl⟩, w1, ?_, by simp⟩
    · rw [hlo, F_V_nil_iff]; exact hl1
    · rw [sumC_denote]; exact ⟨c, by simp [hcl], rfl⟩
    · rw [hlo]; exact hw1

def RR (K : ℕ) : ERegex (Fin (K+1)) := (List.range K).foldr (fun j R => inter (D (K+1) j) R) (E K)

lemma foldr_denote (K : ℕ) (Sig : Set (Fin (K+1))) (l : List ℕ) (w : List (Fin (K+1))) :
    w ∈ (l.foldr (fun j R => inter (D (K+1) j) R) (E K)).denote Sig ↔
      (∀ j ∈ l, Alt (F j (V w))) ∧ F K (V w) = [0] := by
  induction l with
  | nil => simp [E_denote]
  | cons a l ih =>
    simp only [List.foldr_cons, denote, Set.mem_inter_iff, ih, D_denote, List.mem_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun j hj => hj.elim (fun h => h ▸ h1) (h2 j), h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1 a (Or.inl rfl), fun j hj => h1 j (Or.inr hj), h3⟩

lemma foldr_semi (K : ℕ) (l : List ℕ) :
    (l.foldr (fun j R => inter (D (K+1) j) R) (E K)).IsSemiextended := by
  induction l with
  | nil => simp only [List.foldr_nil, E, ERegex.IsSemiextended, sumC_semi, and_self]
  | cons a l ih =>
    rw [List.foldr_cons]
    refine ⟨?_, ih⟩
    simp only [D, G, ERegex.IsSemiextended, sumC_semi, and_self]

lemma len_filter_le (p : Fin n → Bool) : ((List.finRange n).filter p).length ≤ n := by
  have := List.length_filter_le p (List.finRange n)
  simpa using this

lemma G_size (j : ℕ) (s t : List (Fin n)) (hs : s.length ≤ n) (ht : t.length ≤ n) :
    (G j s t).size ≤ 10 * n + 13 := by
  have := len_filter_le (n := n) (fun c => decide (c.val < j))
  simp only [G, size, sumC_size, lo] at *
  omega

lemma foldr_size (K : ℕ) (l : List ℕ) :
    (l.foldr (fun j R => inter (D (K+1) j) R) (E K)).size ≤ l.length * (20 * (K+1) + 28) + 4 * (K+1) + 9 := by
  induction l with
  | nil =>
    have := len_filter_le (n := K+1) (fun c => decide (c.val < K))
    simp only [List.foldr_nil, E, size, sumC_size, lo, List.length_singleton] at *
    omega
  | cons a l ih =>
    rw [List.foldr_cons]
    simp only [size, List.length_cons]
    have h1 := G_size (n := K+1) a (zl (K+1) a) (pl (K+1) a) (len_filter_le _) (len_filter_le _)
    have h2 := G_size (n := K+1) a (pl (K+1) a) (zl (K+1) a) (len_filter_le _) (len_filter_le _)
    have hD : (D (K+1) a).size ≤ 20 * (K+1) + 27 := by simp only [D, size]; omega
    nlinarith

lemma rot_V (X w : List (Fin n)) : X ~r w ↔ V X ~r V w := by
  constructor
  · intro h; exact h.map _
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hinj : Function.Injective (List.map (Fin.val : Fin n → ℕ)) :=
      List.map_injective_iff.mpr Fin.val_injective
    apply hinj
    simpa [V, List.map_rotate] using hm

end R

theorem main :
    ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (α : Type) (_ : Fintype α) (Y : Set (List α)) (m : ℕ),
        IsYardstick Y m ∧ 2 ^ k < m ∧
        ∃ R : ERegex α, R.IsSemiextended ∧ R.denote Set.univ = Y ∧ R.size ≤ c * k ^ 2 := by
  refine ⟨200, fun k hk => ?_⟩
  obtain ⟨r, hr, hlt⟩ := u_shape (k+1)
  set K := k + 1 with hK
  let x : List (Fin (K+1)) := r.map (fun a => Fin.ofNat (K+1) a)
  have hVx : V (x ++ [Fin.last K]) = u K := by
    rw [hr]
    simp only [x, V, List.map_append, List.map_map, List.map_cons, List.map_nil, Fin.val_last]
    congr 1
    conv_rhs => rw [← List.map_id r]
    apply List.map_congr_left
    intro a ha
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt (show a < K + 1 by have := hlt a ha; omega)]
  refine ⟨Fin (K+1), inferInstance, CYCLE (x ++ [Fin.last K]), 2 ^ K, ⟨x, Fin.last K, ?_, rfl, ?_⟩,
    ?_, RR K, foldr_semi K _, ?_, ?_⟩
  · intro hm
    simp only [x, List.mem_map] at hm
    obtain ⟨a, ha, hae⟩ := hm
    have h1 := hlt a ha
    have := congrArg Fin.val hae
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt (show a < K + 1 by omega)] at this
    omega
  · have := congrArg List.length hVx
    simp [V, u_length] at this
    omega
  · rw [hK]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · ext w
    rw [CYCLE_iff, rot_V, hVx, T, RR, foldr_denote]
    simp
  · have := foldr_size K (List.range K)
    simp only [List.length_range, RR] at *
    rw [hK] at this
    nlinarith
end M116

open AHU.Hierarchy

theorem solution :
    ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ (α : Type) (_ : Fintype α) (Y : Set (List α)) (m : ℕ),
        IsYardstick Y m ∧ 2 ^ k < m ∧
        ∃ R : ERegex α, R.IsSemiextended ∧ R.denote Set.univ = Y ∧ R.size ≤ c * k ^ 2 :=
  M116.main
