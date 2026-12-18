-- Prove2me | solution 1 for DynApproxIdx.Main.native_range_tree_erase_report_fragments
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:49:48.227261+00:00
-- url     : https://prove2.me/submissions/e77e97fe-b8ce-431f-be26-76c8b6f798b2

import Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
set_option autoImplicit false


namespace DynApproxIdx.Main.RangeTree
open DynApproxIdx.Main
open Classical

def SlotLive (ids : List ℕ) (S : Set ℕ) (j : ℕ) : Prop := ∃ i, ids[j]? = some i ∧ i ∈ S

def Occ (lv : ℕ → Prop) (n k r : ℕ) : Prop :=
  ∃ j, r * 2 ^ k ≤ j ∧ j < (r + 1) * 2 ^ k ∧ j < n ∧ lv j

theorem Occ_succ (lv : ℕ → Prop) (n k q : ℕ) :
    Occ lv n (k + 1) q ↔ Occ lv n k (2 * q) ∨ Occ lv n k (2 * q + 1) := by
  unfold Occ
  rw [pow_succ]
  have hP := Nat.two_pow_pos k
  constructor
  · rintro ⟨j, h1, h2, h3, h4⟩
    by_cases hj : j < (2 * q + 1) * 2 ^ k
    · left; exact ⟨j, by nlinarith, hj, h3, h4⟩
    · right; refine ⟨j, by nlinarith, by nlinarith, h3, h4⟩
  · rintro (⟨j, h1, h2, h3, h4⟩ | ⟨j, h1, h2, h3, h4⟩)
    · exact ⟨j, by nlinarith, by nlinarith, h3, h4⟩
    · exact ⟨j, by nlinarith, by nlinarith, h3, h4⟩

theorem occupied_iff (ids : List ℕ) (S : Set ℕ) (k r : ℕ) :
    occupied ids S k r = 1 ↔ Occ (SlotLive ids S) ids.length k r := by
  unfold occupied Occ SlotLive
  have key : (∃ i ∈ ((ids.drop (r * 2 ^ k)).take (2 ^ k)), i ∈ S) ↔
      ∃ j, r * 2 ^ k ≤ j ∧ j < (r + 1) * 2 ^ k ∧ j < ids.length ∧
        ∃ i, ids[j]? = some i ∧ i ∈ S := by
    constructor
    · rintro ⟨i, hi, hS⟩
      rw [List.mem_iff_getElem?] at hi
      obtain ⟨t, ht⟩ := hi
      rw [List.getElem?_take, List.getElem?_drop] at ht
      by_cases htl : t < 2 ^ k
      · rw [if_pos htl] at ht
        refine ⟨r * 2 ^ k + t, by omega, by nlinarith, ?_, i, ht, hS⟩
        exact (List.getElem?_eq_some_iff.mp ht).1
      · rw [if_neg htl] at ht; cases ht
    · rintro ⟨j, h1, h2, h3, i, hi, hS⟩
      refine ⟨i, ?_, hS⟩
      rw [List.mem_iff_getElem?]
      refine ⟨j - r * 2 ^ k, ?_⟩
      rw [List.getElem?_take, List.getElem?_drop, if_pos (by rw [Nat.add_mul, Nat.one_mul] at h2; omega)]
      have : r * 2 ^ k + (j - r * 2 ^ k) = j := by omega
      rw [this]; exact hi
  simp only [key]
  split_ifs with h
  · simp [h]
  · simp [h]

noncomputable def descend (lv : ℕ → Prop) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | k + 1, q => if Occ lv n k (2 * q) then descend lv n k (2 * q) else descend lv n k (2 * q + 1)

theorem descend_spec (lv : ℕ → Prop) (n : ℕ) : ∀ k q, Occ lv n k q →
    q * 2 ^ k ≤ descend lv n k q ∧ descend lv n k q < (q + 1) * 2 ^ k ∧
    descend lv n k q < n ∧ lv (descend lv n k q) ∧
    ∀ j', q * 2 ^ k ≤ j' → j' < descend lv n k q → j' < n → ¬ lv j' := by
  intro k
  induction k with
  | zero =>
    intro q h
    obtain ⟨j, h1, h2, h3, h4⟩ := h
    simp only [pow_zero, mul_one] at h1 h2
    have hj : j = q := by omega
    subst hj
    have hd : descend lv n 0 j = j := rfl
    rw [hd]
    simp only [pow_zero, mul_one]
    exact ⟨le_refl _, by omega, h3, h4, fun j' a b _ => by omega⟩
  | succ k ih =>
    intro q h
    have hs := (Occ_succ lv n k q).mp h
    have hP := Nat.two_pow_pos k
    by_cases hl : Occ lv n k (2 * q)
    · have hd : descend lv n (k + 1) q = descend lv n k (2 * q) := by
        simp [descend, hl]
      rw [hd]
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (2 * q) hl
      rw [pow_succ]
      refine ⟨by nlinarith, by nlinarith, a3, a4, ?_⟩
      intro j' h1 h2 h3
      exact a5 j' (by nlinarith) h2 h3
    · have hr : Occ lv n k (2 * q + 1) := hs.resolve_left hl
      have hd : descend lv n (k + 1) q = descend lv n k (2 * q + 1) := by
        simp [descend, hl]
      rw [hd]
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (2 * q + 1) hr
      rw [pow_succ]
      refine ⟨by nlinarith, by nlinarith, a3, a4, ?_⟩
      intro j' h1 h2 h3
      by_cases hj : j' < (2 * q + 1) * 2 ^ k
      · intro hlv
        exact hl ⟨j', by nlinarith, hj, h3, hlv⟩
      · exact a5 j' (by omega) h2 h3

noncomputable def climb (lv : ℕ → Prop) (n : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, k, p =>
    if p % 2 = 0 ∧ Occ lv n k (p + 1) then some (descend lv n k (p + 1))
    else climb lv n fuel (k + 1) (p / 2)

noncomputable def seekFwd (lv : ℕ → Prop) (n top s : ℕ) : Option ℕ :=
  if Occ lv n 0 s then some s else climb lv n top 0 s

theorem climb_spec (lv : ℕ → Prop) (n top s : ℕ) (hs : s < n) (hn : n ≤ 2 ^ top) :
    ∀ fuel k p, fuel + k = top →
      p * 2 ^ k ≤ s → s < (p + 1) * 2 ^ k →
      (∀ j, s ≤ j → j < (p + 1) * 2 ^ k → j < n → ¬ lv j) →
      (∀ j, climb lv n fuel k p = some j →
        s ≤ j ∧ j < n ∧ lv j ∧ ∀ j', s ≤ j' → j' < j → j' < n → ¬ lv j') ∧
      (climb lv n fuel k p = none → ∀ j', s ≤ j' → j' < n → ¬ lv j') := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p hk h1 h2 h3
    have hk' : k = top := by omega
    subst hk'
    have hp : p = 0 := by
      by_contra hp
      have : 2 ^ k ≤ p * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    subst hp
    refine ⟨?_, ?_⟩
    · intro j hj; simp [climb] at hj
    · intro _ j' a b
      exact h3 j' a (by simpa using (lt_of_lt_of_le b hn)) b
  | succ fuel ih =>
    intro k p hk h1 h2 h3
    have hP := Nat.two_pow_pos k
    by_cases hc : p % 2 = 0 ∧ Occ lv n k (p + 1)
    · have hcl : climb lv n (fuel + 1) k p = some (descend lv n k (p + 1)) := by
        simp [climb, hc]
      obtain ⟨a1, a2, a3, a4, a5⟩ := descend_spec lv n k (p + 1) hc.2
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [hcl] at hj
        cases hj
        refine ⟨by nlinarith, a3, a4, ?_⟩
        intro j' h1' h2' h3'
        by_cases hj' : j' < (p + 1) * 2 ^ k
        · exact h3 j' h1' hj' h3'
        · exact a5 j' (by omega) h2' h3'
      · intro hn'
        rw [hcl] at hn'; cases hn'
    · have hcl : climb lv n (fuel + 1) k p = climb lv n fuel (k + 1) (p / 2) := by
        simp [climb, hc]
      rw [hcl]
      obtain ⟨a, ha⟩ : ∃ a, p = 2 * a ∨ p = 2 * a + 1 := ⟨p / 2, by omega⟩
      have hpa : p / 2 = a := by omega
      rw [hpa]
      have e : (a + 1) * 2 ^ (k + 1) = (2 * a + 2) * 2 ^ k := by ring
      have e0 : a * 2 ^ (k + 1) = 2 * a * 2 ^ k := by ring
      refine ih (k + 1) a (by omega) ?_ ?_ ?_
      · rw [e0]
        rcases ha with ha | ha <;> subst ha <;> nlinarith
      · rw [e]
        rcases ha with ha | ha <;> subst ha <;> nlinarith
      · intro j hj1 hj2 hj3
        rw [e] at hj2
        by_cases hjj : j < (p + 1) * 2 ^ k
        · exact h3 j hj1 hjj hj3
        · rcases ha with ha | ha
          · subst ha
            have hnc : ¬ Occ lv n k (2 * a + 1) := fun ho => hc ⟨by omega, ho⟩
            intro hlv
            exact hnc ⟨j, by omega, by nlinarith, hj3, hlv⟩
          · subst ha
            exfalso
            nlinarith

theorem seekFwd_correct (lv : ℕ → Prop) (n top s : ℕ) (hs : s < n) (hn : n ≤ 2 ^ top) :
    (∀ j, seekFwd lv n top s = some j →
      s ≤ j ∧ j < n ∧ lv j ∧ ∀ j', s ≤ j' → j' < j → j' < n → ¬ lv j') ∧
    (seekFwd lv n top s = none → ∀ j', s ≤ j' → j' < n → ¬ lv j') := by
  unfold seekFwd
  by_cases h0 : Occ lv n 0 s
  · rw [if_pos h0]
    obtain ⟨j, h1, h2, h3, h4⟩ := h0
    simp only [pow_zero, mul_one] at h1 h2
    have : j = s := by omega
    subst this
    refine ⟨?_, by simp⟩
    intro j' hj'
    cases hj'
    exact ⟨le_refl _, h3, h4, fun j'' a b _ => by omega⟩
  · rw [if_neg h0]
    have hnl : ∀ j, s ≤ j → j < (s + 1) * 2 ^ 0 → j < n → ¬ lv j := by
      intro j a b c hlv
      exact h0 ⟨j, by simpa using a, by simpa using b, c, hlv⟩
    exact climb_spec lv n top s hs hn top 0 s (by omega) (by simp) (by simp) hnl

noncomputable def descendR (lv : ℕ → Prop) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | k + 1, q => if Occ lv n k (2 * q + 1) then descendR lv n k (2 * q + 1) else descendR lv n k (2 * q)

theorem descendR_spec (lv : ℕ → Prop) (n : ℕ) : ∀ k q, Occ lv n k q →
    q * 2 ^ k ≤ descendR lv n k q ∧ descendR lv n k q < (q + 1) * 2 ^ k ∧
    descendR lv n k q < n ∧ lv (descendR lv n k q) ∧
    ∀ j', descendR lv n k q < j' → j' < (q + 1) * 2 ^ k → j' < n → ¬ lv j' := by
  intro k
  induction k with
  | zero =>
    intro q h
    obtain ⟨j, h1, h2, h3, h4⟩ := h
    simp only [pow_zero, mul_one] at h1 h2
    have hj : j = q := by omega
    subst hj
    have hd : descendR lv n 0 j = j := rfl
    rw [hd]
    simp only [pow_zero, mul_one]
    exact ⟨le_refl _, by omega, h3, h4, fun j' a b _ => by omega⟩
  | succ k ih =>
    intro q h
    have hs := (Occ_succ lv n k q).mp h
    have hP := Nat.two_pow_pos k
    by_cases hr : Occ lv n k (2 * q + 1)
    · have hd : descendR lv n (k + 1) q = descendR lv n k (2 * q + 1) := by
        simp [descendR, hr]
      rw [hd]
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (2 * q + 1) hr
      rw [pow_succ]
      refine ⟨by nlinarith, by nlinarith, a3, a4, ?_⟩
      intro j' h1 h2 h3
      exact a5 j' h1 (by nlinarith) h3
    · have hl : Occ lv n k (2 * q) := hs.resolve_right hr
      have hd : descendR lv n (k + 1) q = descendR lv n k (2 * q) := by
        simp [descendR, hr]
      rw [hd]
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (2 * q) hl
      rw [pow_succ]
      refine ⟨by nlinarith, by nlinarith, a3, a4, ?_⟩
      intro j' h1 h2 h3
      by_cases hj : j' < (2 * q + 1) * 2 ^ k
      · exact a5 j' h1 hj h3
      · intro hlv
        exact hr ⟨j', by omega, by nlinarith, h3, hlv⟩

noncomputable def climbR (lv : ℕ → Prop) (n : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, k, p =>
    if p % 2 = 1 ∧ Occ lv n k (p - 1) then some (descendR lv n k (p - 1))
    else climbR lv n fuel (k + 1) (p / 2)

noncomputable def seekBwd (lv : ℕ → Prop) (n top s : ℕ) : Option ℕ :=
  if Occ lv n 0 s then some s else climbR lv n top 0 s

theorem climbR_spec (lv : ℕ → Prop) (n top s : ℕ) (hs : s < n) (hn : n ≤ 2 ^ top) :
    ∀ fuel k p, fuel + k = top →
      p * 2 ^ k ≤ s → s < (p + 1) * 2 ^ k →
      (∀ j, p * 2 ^ k ≤ j → j ≤ s → ¬ lv j) →
      (∀ j, climbR lv n fuel k p = some j →
        j ≤ s ∧ j < n ∧ lv j ∧ ∀ j', j < j' → j' ≤ s → ¬ lv j') ∧
      (climbR lv n fuel k p = none → ∀ j', j' ≤ s → ¬ lv j') := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p hk h1 h2 h3
    have hk' : k = top := by omega
    subst hk'
    have hp : p = 0 := by
      by_contra hp
      have : 2 ^ k ≤ p * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    subst hp
    refine ⟨?_, ?_⟩
    · intro j hj; simp [climbR] at hj
    · intro _ j' a
      exact h3 j' (by simp) a
  | succ fuel ih =>
    intro k p hk h1 h2 h3
    have hP := Nat.two_pow_pos k
    by_cases hc : p % 2 = 1 ∧ Occ lv n k (p - 1)
    · have hcl : climbR lv n (fuel + 1) k p = some (descendR lv n k (p - 1)) := by
        simp [climbR, hc]
      obtain ⟨a1, a2, a3, a4, a5⟩ := descendR_spec lv n k (p - 1) hc.2
      obtain ⟨b, hb⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
      have hpb : p - 1 = b := by omega
      rw [hpb] at a1 a2 a3 a4 a5 hcl
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [hcl] at hj
        cases hj
        refine ⟨?_, a3, a4, ?_⟩
        · have : (b + 1) * 2 ^ k ≤ p * 2 ^ k := by subst hb; exact le_refl _
          nlinarith
        · intro j' h1' h2'
          by_cases hj' : j' < (b + 1) * 2 ^ k
          · exact a5 j' h1' hj' (by omega)
          · exact h3 j' (by rw [hb]; omega) h2'
      · intro hn'
        rw [hcl] at hn'; cases hn'
    · have hcl : climbR lv n (fuel + 1) k p = climbR lv n fuel (k + 1) (p / 2) := by
        simp [climbR, hc]
      rw [hcl]
      obtain ⟨a, ha⟩ : ∃ a, p = 2 * a ∨ p = 2 * a + 1 := ⟨p / 2, by omega⟩
      have hpa : p / 2 = a := by omega
      rw [hpa]
      have e : (a + 1) * 2 ^ (k + 1) = (2 * a + 2) * 2 ^ k := by ring
      have e0 : a * 2 ^ (k + 1) = 2 * a * 2 ^ k := by ring
      refine ih (k + 1) a (by omega) ?_ ?_ ?_
      · rw [e0]
        rcases ha with ha | ha <;> subst ha <;> nlinarith
      · rw [e]
        rcases ha with ha | ha <;> subst ha <;> nlinarith
      · intro j hj1 hj2
        rw [e0] at hj1
        by_cases hjj : p * 2 ^ k ≤ j
        · exact h3 j hjj hj2
        · rcases ha with ha | ha
          · subst ha
            exfalso; nlinarith
          · subst ha
            have hnc : ¬ Occ lv n k (2 * a) := fun ho => hc ⟨by omega, by simpa using ho⟩
            intro hlv
            exact hnc ⟨j, hj1, by nlinarith, by omega, hlv⟩

theorem seekBwd_correct (lv : ℕ → Prop) (n top s : ℕ) (hs : s < n) (hn : n ≤ 2 ^ top) :
    (∀ j, seekBwd lv n top s = some j →
      j ≤ s ∧ j < n ∧ lv j ∧ ∀ j', j < j' → j' ≤ s → ¬ lv j') ∧
    (seekBwd lv n top s = none → ∀ j', j' ≤ s → ¬ lv j') := by
  unfold seekBwd
  by_cases h0 : Occ lv n 0 s
  · rw [if_pos h0]
    obtain ⟨j, h1, h2, h3, h4⟩ := h0
    simp only [pow_zero, mul_one] at h1 h2
    have : j = s := by omega
    subst this
    refine ⟨?_, by simp⟩
    intro j' hj'
    cases hj'
    exact ⟨le_refl _, h3, h4, fun j'' a b => by omega⟩
  · rw [if_neg h0]
    have hnl : ∀ j, s * 2 ^ 0 ≤ j → j ≤ s → ¬ lv j := by
      intro j a b hlv
      exact h0 ⟨j, a, by simpa using (Nat.lt_succ_of_le b), by omega, hlv⟩
    exact climbR_spec lv n top s hs hn top 0 s (by omega) (by simp) (by simp) hnl

noncomputable def fst (S : Set ℕ) (l : List ℕ) : ℕ :=
  ((l.find? (fun x => decide (x ∈ S))).map Nat.succ).getD 0

theorem nextLive_eq_fst (ids : List ℕ) (S : Set ℕ) (s : ℕ) :
    nextLive ids S s = fst S (ids.drop (s + 1)) := by
  unfold nextLive fst
  rfl

theorem fst_pos {S : Set ℕ} {l : List ℕ} {y : ℕ} (h : fst S l = y + 1) : y ∈ l := by
  induction l with
  | nil => simp [fst] at h
  | cons x xs ih =>
    by_cases hx : x ∈ S
    · have : fst S (x :: xs) = x + 1 := by simp [fst, List.find?_cons, hx]
      rw [this] at h
      have : x = y := by omega
      simp [this]
    · have : fst S (x :: xs) = fst S xs := by simp [fst, List.find?_cons, hx]
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem fst_erase_notmem (S : Set ℕ) (i : ℕ) : ∀ l : List ℕ, i ∉ l → fst (S \ {i}) l = fst S l := by
  intro l
  induction l with
  | nil => intro _; simp [fst]
  | cons x xs ih =>
    intro h
    have hxi : x ≠ i := fun e => h (by simp [e])
    have hxs : i ∉ xs := fun e => h (List.mem_cons_of_mem _ e)
    by_cases hx : x ∈ S
    · have e1 : fst S (x :: xs) = x + 1 := by simp [fst, List.find?_cons, hx]
      have e2 : fst (S \ {i}) (x :: xs) = x + 1 := by simp [fst, List.find?_cons, hx, hxi]
      rw [e1, e2]
    · have e1 : fst S (x :: xs) = fst S xs := by simp [fst, List.find?_cons, hx]
      have hxS' : x ∉ S \ {i} := fun h' => hx h'.1
      have e2 : fst (S \ {i}) (x :: xs) = fst (S \ {i}) xs := by simp [fst, hx]
      rw [e1, e2, ih hxs]

theorem fst_erase (S : Set ℕ) (i : ℕ) (hi : i ∈ S) :
    ∀ (pre post : List ℕ), (pre ++ i :: post).Nodup →
      fst (S \ {i}) (pre ++ i :: post) =
        if fst S (pre ++ i :: post) = i + 1 then fst S post else fst S (pre ++ i :: post) := by
  intro pre
  induction pre with
  | nil =>
    intro post hnd
    have hnd' := List.nodup_cons.mp hnd
    have e1 : fst S (i :: post) = i + 1 := by simp [fst, List.find?_cons, hi]
    have e2 : fst (S \ {i}) (i :: post) = fst (S \ {i}) post := by simp [fst, List.find?_cons]
    simp only [List.nil_append]
    rw [e2, e1, if_pos rfl, fst_erase_notmem S i post hnd'.1]
  | cons x pre ih =>
    intro post hnd
    have hnd' := List.nodup_cons.mp hnd
    have hxi : x ≠ i := fun e => hnd'.1 (by simp [e])
    by_cases hx : x ∈ S
    · have e1 : fst S (x :: (pre ++ i :: post)) = x + 1 := by simp [fst, List.find?_cons, hx]
      have e2 : fst (S \ {i}) (x :: (pre ++ i :: post)) = x + 1 := by
        simp [fst, List.find?_cons, hx, hxi]
      simp only [List.cons_append]
      rw [e2, e1, if_neg (by omega)]
    · have e1 : fst S (x :: (pre ++ i :: post)) = fst S (pre ++ i :: post) := by
        simp [fst, List.find?_cons, hx]
      have hxS' : x ∉ S \ {i} := fun h' => hx h'.1
      have e2 : fst (S \ {i}) (x :: (pre ++ i :: post)) = fst (S \ {i}) (pre ++ i :: post) := by
        simp [fst, hx]
      simp only [List.cons_append]
      rw [e2, e1, ih post hnd'.2]

theorem nextLive_erase (ids : List ℕ) (S : Set ℕ) (i s0 t : ℕ) (hnd : ids.Nodup)
    (hs0 : ids[s0]? = some i) (hi : i ∈ S) (ht : t ≠ s0) :
    nextLive ids (S \ {i}) t =
      if nextLive ids S t = i + 1 then nextLive ids S s0 else nextLive ids S t := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hs0
  have hdrop : ids.drop s0 = i :: ids.drop (s0 + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hget]
  rw [nextLive_eq_fst, nextLive_eq_fst, nextLive_eq_fst]
  by_cases hts : t < s0
  · have e : (ids.drop (t + 1)).drop (s0 - t - 1) = ids.drop s0 := by
      rw [List.drop_drop]; congr 1; omega
    have hsplit : ids.drop (t + 1) =
        (ids.drop (t + 1)).take (s0 - t - 1) ++ i :: ids.drop (s0 + 1) := by
      conv_lhs => rw [← List.take_append_drop (s0 - t - 1) (ids.drop (t + 1))]
      rw [e, hdrop]
    have hnd2 : ((ids.drop (t + 1)).take (s0 - t - 1) ++ i :: ids.drop (s0 + 1)).Nodup := by
      rw [← hsplit]; exact hnd.sublist (List.drop_sublist _ _)
    rw [hsplit]
    exact fst_erase S i hi _ _ hnd2
  · have hts' : s0 < t := by omega
    have hnd2 : (ids.drop (t + 1)).Nodup := hnd.sublist (List.drop_sublist _ _)
    have hnot : i ∉ ids.drop (t + 1) := by
      intro hmem
      rw [List.mem_iff_getElem?] at hmem
      obtain ⟨m, hm⟩ := hmem
      rw [List.getElem?_drop] at hm
      obtain ⟨hlt2, hget2⟩ := List.getElem?_eq_some_iff.mp hm
      have := (List.Nodup.getElem_inj_iff hnd).mp (hget2.trans hget.symm)
      omega
    rw [fst_erase_notmem S i _ hnot]
    have hne : fst S (ids.drop (t + 1)) ≠ i + 1 := fun h => hnot (fst_pos h)
    rw [if_neg hne]

theorem mem_block_iff (s0 k r : ℕ) :
    (r * 2 ^ k ≤ s0 ∧ s0 < (r + 1) * 2 ^ k) ↔ s0 / 2 ^ k = r := by
  have hP := Nat.two_pow_pos k
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hP).mpr h2)
    · exact (Nat.le_div_iff_mul_le hP).mpr h1
  · intro h
    subst h
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self _)⟩

theorem Occ_erase_far (ids : List ℕ) (S : Set ℕ) (i s0 k r : ℕ) (hnd : ids.Nodup)
    (hs0 : ids[s0]? = some i) (hr : s0 / 2 ^ k ≠ r) :
    Occ (SlotLive ids (S \ {i})) ids.length k r ↔ Occ (SlotLive ids S) ids.length k r := by
  constructor
  · rintro ⟨j, h1, h2, h3, i', hi', hS⟩
    exact ⟨j, h1, h2, h3, i', hi', hS.1⟩
  · rintro ⟨j, h1, h2, h3, i', hi', hS⟩
    refine ⟨j, h1, h2, h3, i', hi', hS, ?_⟩
    intro hii
    rw [Set.mem_singleton_iff] at hii
    subst hii
    obtain ⟨hl1, hg1⟩ := List.getElem?_eq_some_iff.mp hi'
    obtain ⟨hl2, hg2⟩ := List.getElem?_eq_some_iff.mp hs0
    have := (List.Nodup.getElem_inj_iff hnd).mp (hg1.trans hg2.symm)
    subst this
    exact hr ((mem_block_iff _ k r).mp ⟨h1, h2⟩)

theorem Occ_erase_self (ids : List ℕ) (S : Set ℕ) (i s0 : ℕ) (hs0 : ids[s0]? = some i) :
    ¬ Occ (SlotLive ids (S \ {i})) ids.length 0 s0 := by
  rintro ⟨j, h1, h2, h3, i', hi', hS⟩
  simp only [pow_zero, mul_one] at h1 h2
  have : j = s0 := by omega
  subst this
  rw [hs0] at hi'
  cases hi'
  exact hS.2 rfl

def sib (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p - 1

noncomputable def ancBit (ids : List ℕ) (S : Set ℕ) (s0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if ancBit ids S s0 k = 1 then 1
    else if Occ (SlotLive ids S) ids.length k (sib (s0 / 2 ^ k)) then 1 else 0

theorem ancBit_correct (ids : List ℕ) (S : Set ℕ) (i s0 : ℕ) (hnd : ids.Nodup)
    (hs0 : ids[s0]? = some i) :
    ∀ k, ancBit ids S s0 k = 1 ↔ Occ (SlotLive ids (S \ {i})) ids.length k (s0 / 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    simp only [ancBit, pow_zero, Nat.div_one]
    constructor
    · intro h; omega
    · intro h; exact absurd h (Occ_erase_self ids S i s0 hs0)
  | succ k ih =>
    have hdiv : s0 / 2 ^ (k + 1) = s0 / 2 ^ k / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, Occ_succ]
    set p := s0 / 2 ^ k with hp
    have hsib : Occ (SlotLive ids (S \ {i})) ids.length k (sib p) ↔
        Occ (SlotLive ids S) ids.length k (sib p) := by
      apply Occ_erase_far ids S i s0 k (sib p) hnd hs0
      unfold sib; split_ifs <;> omega
    have hpair : (Occ (SlotLive ids (S \ {i})) ids.length k (2 * (p / 2)) ∨
        Occ (SlotLive ids (S \ {i})) ids.length k (2 * (p / 2) + 1)) ↔
        (Occ (SlotLive ids (S \ {i})) ids.length k p ∨
         Occ (SlotLive ids (S \ {i})) ids.length k (sib p)) := by
      by_cases hev : p % 2 = 0
      · have h1 : 2 * (p / 2) = p := by omega
        have h2 : 2 * (p / 2) + 1 = sib p := by unfold sib; rw [if_pos hev]; omega
        rw [h2, h1]
      · have h1 : 2 * (p / 2) + 1 = p := by omega
        have h2 : 2 * (p / 2) = sib p := by unfold sib; rw [if_neg hev]; omega
        rw [h1, h2, or_comm]
    rw [hpair, ← ih, hsib]
    rw [ancBit]
    simp only [← hp]
    by_cases hb : ancBit ids S s0 k = 1
    · simp [hb]
    · by_cases ho : Occ (SlotLive ids S) ids.length k (sib p) <;> simp [hb, ho]

end DynApproxIdx.Main.RangeTree
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxHeartbeats 1600000

abbrev Run (R : ℕ) (c : Cmd) (s : NatState) (B : ℕ) (P : NatState → Prop) :=
  ∃ n t, BEval R c s n t ∧ n ≤ B ∧ P t

def Frame (s t : NatState) : Prop := t.input = s.input ∧ t.output = s.output ∧
  ∀ j, (j < 35 ∨ 41 < j) → t.mem j = s.mem j
theorem Frame.refl (s : NatState) : Frame s s := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Frame.trans {s t u : NatState} (h : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun i hi => (g.2.2 i hi).trans (h.2.2 i hi)⟩
theorem Frame.put (s : NatState) (j v : ℕ) (lo : 35 ≤ j) (hi : j ≤ 41) : Frame s (s.put j v) :=
  ⟨rfl,rfl,fun _ _ => Function.update_of_ne (by omega) _ _⟩

structure Tree (R : ℕ) (lv : ℕ → Prop) (n l : ℕ) (s : NatState) : Prop where
  big : 128 < R
  tall : l < R
  wide : 2^l < R
  bounded : 2*n+2 < R
  level : s.mem 12 = l
  block : s.mem 13 < R
  len : s.mem 14 = n
  bits : ∀ k ≤ l, ∀ p, p * 2^k < n →
    s.mem (addr 6 l (s.mem 13) (Nat.pair k p)) = if Occ lv n k p then 1 else 0
variable {R n l k p : ℕ} {lv : ℕ → Prop} {s t u : NatState}
theorem Tree.frame (h : Tree R lv n l s) (g : Frame s t) : Tree R lv n l t := by
  refine ⟨h.big,h.tall,h.wide,h.bounded,?_,?_,?_,?_⟩
  · rw [g.2.2 12 (by omega),h.level]
  · rw [g.2.2 13 (by omega)];exact h.block
  · rw [g.2.2 14 (by omega),h.len]
  · intro i hi j hj
    rw [g.2.2 13 (by omega),g.2.2 _ (by right;unfold addr;omega),h.bits i hi j hj]

def bit := table 6 (reg 12) (reg 13) (.bin .pair (reg 35) (reg 40))
def test (yes no : Cmd) := Cmd.ifLt (reg 40*reg 37) (reg 14) (.ifLt 0 bit yes no) no

theorem do_test (h : Tree R lv n l s) (hk : k ≤ l) (hp : p < R)
    (a : s.mem 35 = k) (b : s.mem 37 = 2^k) (c : s.mem 40 = p)
    {yes no : Cmd} {B : ℕ} {P : NatState → Prop}
    (hy : Occ lv n k p → Run R yes s B P) (hn : ¬Occ lv n k p → Run R no s B P) :
    Run R (test yes no) s (2+B) P := by
  have big := h.big
  have hk' := h.tall
  have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans_lt h.wide
  have nR := h.bounded
  have le := h.len
  have sm : (reg 40*reg 37 : Expr).small R s.mem ∧ (reg 14).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by omega⟩,Or.inl (by decide),by omega⟩,Or.inl (by decide),by omega⟩
  by_cases inside : p * 2^k < n
  · have cmp : (reg 40*reg 37 : Expr).eval s.mem < (reg 14).eval s.mem := by
      change s.mem 40 * s.mem 37 < s.mem 14
      rw [c,b,le];exact inside
    have eq : (address 6 (reg 12) (reg 13) (.bin .pair (reg 35) (reg 40))).eval s.mem =
        addr 6 l (s.mem 13) (Nat.pair k p) := by
      change addr 6 (s.mem 12) (s.mem 13) (Nat.pair (s.mem 35) (s.mem 40)) = _
      rw [h.level,a,c]
    have bv : bit.eval s.mem = if Occ lv n k p then 1 else 0 := by
      unfold bit table; rw [Expr.eval,eq,h.bits k hk p inside]
    have sb : (0 : Expr).small R s.mem ∧ bit.small R s.mem := by
      refine ⟨by change 0 < R; omega,?_,?_,show bit.eval s.mem < R by rw [bv];split <;> omega⟩
      · change 128 < R ∧ 6 < R ∧ (Outside 64 12 ∧ s.mem 12 < R) ∧
          (Outside 64 13 ∧ s.mem 13 < R) ∧ (Outside 64 35 ∧ s.mem 35 < R) ∧ Outside 64 40 ∧ s.mem 40 < R
        have := h.level;have := h.block
        simp [Outside] <;> omega
      · rw [eq];exact Or.inr (Nat.le_add_right _ _)
    by_cases occ : Occ lv n k p
    · obtain ⟨m,t,he,hm,ht⟩ := hy occ
      rw [if_pos occ] at bv
      exact ⟨_,t,.yes sm cmp (.yes sb (by change 0 < bit.eval _;omega) he),by omega,ht⟩
    · obtain ⟨m,t,he,hm,ht⟩ := hn occ
      rw [if_neg occ] at bv
      exact ⟨_,t,.yes sm cmp (.no sb (by change bit.eval _ ≤ 0;omega) he),by omega,ht⟩
  · have neg : ¬Occ lv n k p := by rintro ⟨i,_,_,_,_⟩;omega
    obtain ⟨m,t,he,hm,ht⟩ := hn neg
    have cmp : (reg 14).eval s.mem ≤ (reg 40*reg 37 : Expr).eval s.mem := by
      change s.mem 14 ≤ s.mem 40 * s.mem 37
      rw [le,c,b];omega
    exact ⟨_,t,.no sm cmp he, by omega, ht⟩

def prefer (f : Bool) (p : ℕ) := if f then 2*p else 2*p+1
def other (f : Bool) (p : ℕ) := if f then 2*p+1 else 2*p
def cand (f : Bool) : Expr := if f then 2*reg 36 else 2*reg 36+1
def downBody (f : Bool) := cmds [.set 35 (reg 35-1),.set 37 (reg 37/2),.set 40 (cand f),
   .set 41 (cand (!f)),test (.set 36 (reg 40)) (.set 36 (reg 41))]
def down (f : Bool) := Cmd.whileLt 0 (reg 35) (downBody f)
noncomputable def result (f : Bool) (lv : ℕ → Prop) (n k p : ℕ) :=
  if f then descend lv n k p else descendR lv n k p

theorem down_result (f : Bool) (h : Tree R lv n l s) (hk : k ≤ l) (ho : Occ lv n k p)
    (a : s.mem 35 = k) (b : s.mem 37 = 2^k) (c : s.mem 36 = p) :
    Run R (down f) s (8*k+1) (fun t => Frame s t ∧ t.mem 36 = result f lv n k p) := by
  induction k generalizing s p with
  | zero =>
    have := h.big
    exact ⟨_,s,.stop ⟨by change 0 < R;omega,Or.inl (by decide),by omega⟩
      (by change s.mem 35 ≤ 0;omega),by omega,.refl _,by cases f <;> exact c⟩
  | succ k ih =>
    have ht := h.tall
    have hw := h.wide
    have hb := h.big
    have hn := h.bounded
    have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans_lt hw
    have hp : p < n := by
      obtain ⟨j,hj,_,hj',_⟩ := ho
      exact (Nat.le_mul_of_pos_right p (Nat.two_pow_pos _)).trans_lt (hj.trans_lt hj')
    let x := s.put 35 k
    let y := x.put 37 (2^k)
    let z := y.put 40 (prefer f p)
    let v := z.put 41 (other f p)
    have ex : BEval R (.set 35 (reg 35-1)) s 1 x := by
      have e : (reg 35-1 : Expr).eval s.mem = k := by change s.mem 35 - 1 = k;omega
      unfold x;rw [← e];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 1< R;omega⟩
    have ey : BEval R (.set 37 (reg 37/2)) x 1 y := by
      have e : (reg 37/2 : Expr).eval x.mem = 2^k := by
        change x.mem 37 / 2 = _
        simp [x,NatState.put,b,pow_succ]
      unfold y;rw [← e]; exact .set ⟨⟨Or.inl (by decide),by simp [x,NatState.put];omega⟩,by change 2< R;omega⟩
    have setCand (g : Bool) (st : NatState) (i : ℕ) (h36 : st.mem 36 = p) :
        BEval R (.set i (cand g)) st 1 (st.put i (prefer g p)) := by
      have e : (cand g).eval st.mem = prefer g p := by cases g <;> simp [cand,prefer,Expr.eval,Op.nat,h36] <;> rfl
      rw [← e];apply Executes.set
      cases g <;> simp [cand,Expr.small,Outside,h36] <;> omega
    have ez : BEval R (.set 40 (cand f)) y 1 z := setCand f y _ (by simp [y,x,NatState.put,c])
    have ev : BEval R (.set 41 (cand (!f))) z 1 v := by
      have e : other f p = prefer (!f) p := by cases f <;> rfl
      unfold v;rw [e];exact setCand _ _ _ (by simp [z,y,x,NatState.put,c])
    have fg : Frame s v := by
      exact (((Frame.put s 35 k (by decide) (by decide)).trans
       (Frame.put x 37 (2^k) (by decide) (by decide))).trans
       (Frame.put y 40 (prefer f p) (by decide) (by decide))).trans
       (Frame.put z 41 (other f p) (by decide) (by decide))
    let q := if Occ lv n k (prefer f p) then prefer f p else other f p
    have oq : Occ lv n k q := by
      have := (Occ_succ lv n k p).mp ho
      cases f <;> simp only [q,prefer,other,Bool.false_eq_true,if_false,if_true] <;> split <;> tauto
    have res : result f lv n (k+1) p = result f lv n k q := by
      cases f <;> simp only [q,prefer,other,result,Bool.false_eq_true,if_false,if_true,descend,descendR] <;> split <;> rfl
    have vx : v.mem 35 = k := by simp [v,z,y,x,NatState.put]
    have vy : v.mem 37 = 2^k := by simp [v,z,y,NatState.put]
    have vz : v.mem 40 = prefer f p := by simp [v,z,NatState.put]
    have vv : v.mem 41 = other f p := by simp [v,NatState.put]
    have cp : prefer f p < R := by unfold prefer;split <;> omega
    have co : other f p < R := by unfold other;split <;> omega
    have select : Run R (test (.set 36 (reg 40)) (.set 36 (reg 41))) v (2+1) (fun t => t = v.put 36 q) := by
      apply do_test (h.frame fg) (by omega) cp vx vy vz
      · intro hq;refine ⟨_,_,.set ⟨Or.inl (by decide),by omega⟩,by omega,?_⟩
        change v.put 36 (v.mem 40) = _;rw [vz];simp [q,hq]
      · intro hq;refine ⟨_,_,.set ⟨Or.inl (by decide),by omega⟩,by omega,?_⟩
        change v.put 36 (v.mem 41) = _;rw [vv];simp [q,hq]
    obtain ⟨m,t,sel,hm,he⟩ := select
    subst t
    have ff := fg.trans (Frame.put v 36 q (by decide) (by decide))
    obtain ⟨j,u,eu,hj,fu,hu⟩ := ih (h.frame ff) (by omega) oq
      (by simp [NatState.put,vx]) (by simp [NatState.put,vy]) (by simp [NatState.put])
    rw [res]
    exact ⟨_,u,.more ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
      (by change 0 < s.mem 35;omega)
      (.seq ex (.seq ey (.seq ez (.seq ev (.seq sel (.skip _)))))) eu,by omega,ff.trans fu,hu⟩
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxHeartbeats 1300000
variable {R n l k p : ℕ} {lv : ℕ → Prop} {s t u : NatState}

def has (f : Bool) : Expr := if f then 1 - reg 36%2 else reg 36%2
def sibling (f : Bool) : Expr := if f then reg 36+1 else reg 36-1
def sibNode (f : Bool) (p : ℕ) := if f then p+1 else p-1
def eligible (f : Bool) (p : ℕ) := p%2 = if f then 0 else 1
def mark := cmds [.set 36 (reg 40), .set 38 1]
def probe (f : Bool) := Cmd.ifLt 0 (has f)
  (cmds [.set 40 (sibling f),test mark .skip]) .skip
def Found (f : Bool) (lv : ℕ → Prop) (n k p : ℕ) :=
  eligible f p ∧ Occ lv n k (sibNode f p)
theorem probe_trace (f : Bool) (h : Tree R lv n l s) (hk : k ≤ l) (hp : p < n)
    (a : s.mem 35 = k) (b : s.mem 37 = 2^k) (c : s.mem 36 = p)
    (d : s.mem 38 = 0) :
    Run R (probe f) s 6 (fun t =>
      Frame s t ∧ t.mem 35 = k ∧ t.mem 37 = 2^k ∧ t.mem 39 = s.mem 39 ∧
      ((Found f lv n k p ∧ t.mem 36 = sibNode f p ∧ t.mem 38 = 1) ∨
       (¬Found f lv n k p ∧ t.mem 36 = p ∧ t.mem 38 = 0))) := by
  have big := h.big; have bn := h.bounded
  have ok : (0 : Expr).small R s.mem ∧ (has f).small R s.mem := by
    have mod : (reg 36%2 : Expr).small R s.mem := ⟨⟨Or.inl (by decide),by omega⟩,by change 2< R;omega⟩
    refine ⟨by change 0< R;omega,?_⟩
    cases f
    · exact mod
    · exact ⟨by change 1< R;omega,mod⟩
  have cmp : (0 : Expr).eval s.mem < (has f).eval s.mem ↔ eligible f p := by
    cases f
    · change 0 < s.mem 36 % 2 ↔ p%2 = 1;omega
    · change 0 < 1 - s.mem 36 % 2 ↔ p%2 = 0;omega
  by_cases el : eligible f p
  · let v := s.put 40 (sibNode f p)
    have fr := Frame.put s 40 (sibNode f p) (by decide) (by decide)
    have e : (sibling f).eval s.mem = sibNode f p := by
      cases f
      · change s.mem 36-1=p-1;omega
      · change s.mem 36+1=p+1;omega
    have es : BEval R (.set 40 (sibling f)) s 1 v := by
      unfold v;rw [← e];apply Executes.set
      cases f <;> exact ⟨⟨Or.inl (by decide),by omega⟩,by change 1< R;omega⟩
    have vn : sibNode f p < R := by unfold sibNode;split <;> omega
    have va : v.mem 35 = k := by simp [v,NatState.put,a]
    have vb : v.mem 37 = 2^k := by simp [v,NatState.put,b]
    have vc : v.mem 40 = sibNode f p := by simp [v,NatState.put]
    have r : Run R (test mark .skip) v (2+2) (fun t =>
      Frame s t ∧ t.mem 35 = k ∧ t.mem 37 = 2^k ∧ t.mem 39 = s.mem 39 ∧
      ((Found f lv n k p ∧ t.mem 36 = sibNode f p ∧ t.mem 38 = 1) ∨
       (¬Found f lv n k p ∧ t.mem 36 = p ∧ t.mem 38 = 0))) := by
      apply do_test (h.frame fr) hk vn va vb vc
      · intro good
        have move : BEval R (.set 36 (reg 40)) v 1 (v.put 36 (v.mem 40)) :=
          .set ⟨Or.inl (by decide),by omega⟩
        have signal : BEval R (.set 38 1) (v.put 36 (v.mem 40)) 1 ((v.put 36 (v.mem 40)).put 38 1) :=
          .set (by change 1< R;omega)
        refine ⟨_,_,.seq move (.seq signal (.skip _)),by omega,?_,?_,?_,?_,Or.inl ⟨⟨el,good⟩,?_,?_⟩⟩
        · exact (fr.trans (Frame.put v 36 _ (by decide) (by decide))).trans
            (Frame.put _ 38 _ (by decide) (by decide))
        all_goals simp [v,NatState.put,a,b]
      · intro bad
        refine ⟨_,_,.skip _,by omega,fr,va,vb,?_,Or.inr ⟨fun x => bad x.2,?_,?_⟩⟩
        all_goals simp [v,NatState.put,c,d]
    obtain ⟨m,t,ht,hb,post⟩ := r
    exact ⟨_,t,.yes ok (cmp.mpr el) (.seq es (.seq ht (.skip _))),by omega,post⟩
  · exact ⟨_,_,.no ok (le_of_not_gt (mt cmp.mp el)) (.skip _),by omega,.refl _,a,b,rfl,
      Or.inr ⟨fun x => el x.1,c,d⟩⟩
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxHeartbeats 1600000
variable {R n l k p : ℕ} {lv : ℕ → Prop} {s t u : NatState}

def advance := cmds [.set 36 (reg 36/2),incr 35,.set 37 (2*reg 37)]
def upBody (f : Bool) := Cmd.ifLt 0 (reg 38) (.set 39 0)
  (.ifLt (reg 35) (reg 12) (cmds [probe f,.ifLt (reg 38) 1 advance .skip]) (.set 39 0))
def up (f : Bool) := Cmd.whileLt 0 (reg 39) (upBody f)
noncomputable def answer (f : Bool) (lv : ℕ → Prop) (n fuel k p : ℕ) :=
  if f then climb lv n fuel k p else climbR lv n fuel k p

def Finish (f : Bool) (lv : ℕ → Prop) (n l : ℕ) (ans : Option ℕ) (t : NatState) : Prop :=
  (ans = none ∧ t.mem 38 = 0) ∨
  ∃ i q, i ≤ l ∧ Occ lv n i q ∧ t.mem 35 = i ∧ t.mem 37 = 2^i ∧
    t.mem 36 = q ∧ t.mem 38 = 1 ∧ ans = some (result f lv n i q)

theorem climb_trace (f : Bool) (fuel : ℕ) (h : Tree R lv n l s)
    (hk : k + fuel = l) (hp : p < n)
    (a : s.mem 35 = k) (b : s.mem 37 = 2^k) (c : s.mem 36 = p)
    (d : s.mem 38 = 0) (g : s.mem 39 = 1) :
    Run R (up f) s (14*fuel+5)
      (fun t => Frame s t ∧ Finish f lv n l (answer f lv n fuel k p) t) := by
  induction fuel generalizing s k p with
  | zero =>
    have big := h.big;have tall := h.tall;have wide := h.wide;have bn := h.bounded
    have lev := h.level
    have ok : (0 : Expr).small R s.mem ∧ (reg 39).small R s.mem :=
      ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
    have ok' : (0 : Expr).small R s.mem ∧ (reg 38).small R s.mem :=
      ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
    have ok'' : (reg 35).small R s.mem ∧ (reg 12).small R s.mem :=
      ⟨⟨Or.inl (by decide),by omega⟩,Or.inl (by decide),by omega⟩
    have active : (0:Expr).eval s.mem < (reg 39).eval s.mem := by change 0 < s.mem 39;omega
    have dead : (reg 38).eval s.mem ≤ (0:Expr).eval s.mem := by change s.mem 38 ≤ 0;omega
    have stop (v : NatState) : BEval R (up f) (v.put 39 0) 1 (v.put 39 0) :=
      .stop ⟨by change 0< R;omega,Or.inl (by decide),by simp [NatState.put];omega⟩
        (by simp [Expr.eval,NatState.put])
    have clear (v : NatState) : BEval R (.set 39 0) v 1 (v.put 39 0) :=
      .set (by change 0< R;omega)
    have endLevel : (reg 12).eval s.mem ≤ (reg 35).eval s.mem := by
      change s.mem 12 ≤ s.mem 35;omega
    exact ⟨_,_,.more ok active (.no ok' dead (.no ok'' endLevel (clear s))) (stop s), by omega,
      Frame.put s 39 _ (by decide) (by decide),Or.inl ⟨by cases f <;> rfl,by simp [NatState.put,d]⟩⟩
  | succ fuel ih =>
    have big := h.big;have tall := h.tall;have wide := h.wide;have bn := h.bounded
    have lev := h.level
    have ok : (0 : Expr).small R s.mem ∧ (reg 39).small R s.mem :=
      ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
    have ok' : (0 : Expr).small R s.mem ∧ (reg 38).small R s.mem :=
      ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
    have ok'' : (reg 35).small R s.mem ∧ (reg 12).small R s.mem :=
      ⟨⟨Or.inl (by decide),by omega⟩,Or.inl (by decide),by omega⟩
    have active : (0:Expr).eval s.mem < (reg 39).eval s.mem := by change 0 < s.mem 39;omega
    have dead : (reg 38).eval s.mem ≤ (0:Expr).eval s.mem := by change s.mem 38 ≤ 0;omega
    have stop (v : NatState) : BEval R (up f) (v.put 39 0) 1 (v.put 39 0) :=
      .stop ⟨by change 0< R;omega,Or.inl (by decide),by simp [NatState.put];omega⟩
        (by simp [Expr.eval,NatState.put])
    have clear (v : NatState) : BEval R (.set 39 0) v 1 (v.put 39 0) :=
      .set (by change 0< R;omega)
    have moreLevel : (reg 35).eval s.mem < (reg 12).eval s.mem := by
      change s.mem 35 < s.mem 12;omega
    obtain ⟨m,v,ev,hm,fr,va,vb,vg,choice⟩ := probe_trace f h (by omega) hp a b c d
    rw [g] at vg
    rcases choice with ⟨found,vc,vd⟩ | ⟨miss,vc,vd⟩
    · have pass : BEval R (.ifLt (reg 38) 1 advance .skip) v 1 v :=
        .no ⟨⟨Or.inl (by decide),by omega⟩,by change 1< R;omega⟩
          (by change 1 ≤ v.mem 38;omega) (.skip _)
      have body : BEval R (upBody f) s (1+(1+(m+(1+0)))) v :=
        .no ok' dead (.yes ok'' moreLevel (.seq ev (.seq pass (.skip _))))
      have finish : BEval R (up f) v (1+(1+1)+1) (v.put 39 0) :=
        .more ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
          (by change 0 < v.mem 39;omega)
          (.yes ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
            (by change 0 < v.mem 38;omega) (clear v)) (stop v)
      refine ⟨_,_,.more ok active body finish,by omega,fr.trans (Frame.put v 39 _ (by decide) (by decide)),
        Or.inr ⟨k,sibNode f p,by omega,found.2,?_,?_,?_,?_,?_⟩⟩
      · simp [NatState.put,va]
      · simp [NatState.put,vb]
      · simp [NatState.put,vc]
      · simp [NatState.put,vd]
      · cases f <;> simp [Found,eligible,sibNode] at found <;>
          simp [answer,climb,climbR,found.1,found.2,result,sibNode]
    · let x := v.put 36 (p/2)
      let y := x.put 35 (k+1)
      let z := y.put 37 (2^(k+1))
      have ex : BEval R (.set 36 (reg 36/2)) v 1 x := by
        have eq : (reg 36/2 : Expr).eval v.mem = p/2 := by change v.mem 36/2 = _;rw [vc]
        unfold x; rw [← eq]
        exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 2< R;omega⟩
      have ey : BEval R (incr 35) x 1 y := by
        have eq : (reg 35+1 : Expr).eval x.mem = k+1 := by change x.mem 35+1 = _;simp [x,NatState.put,va]
        unfold y;rw [← eq]
        exact .set ⟨⟨Or.inl (by decide),by simp [x,NatState.put];omega⟩,by change 1< R;omega⟩
      have ez : BEval R (.set 37 (2*reg 37)) y 1 z := by
        have eq : (2*reg 37 : Expr).eval y.mem = 2^(k+1) := by
          change 2*y.mem 37 = _;simp [y,x,NatState.put,vb,pow_succ,Nat.mul_comm]
        have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ l)).trans_lt wide
        unfold z;rw [← eq]
        exact .set ⟨by change 2< R;omega,Or.inl (by decide),by simp [x,y,NatState.put];omega⟩
      have go : BEval R (.ifLt (reg 38) 1 advance .skip) v (1+(1+(1+(1+0)))) z :=
        .yes ⟨⟨Or.inl (by decide),by omega⟩,by change 1< R;omega⟩
          (by change v.mem 38 < 1;omega) (.seq ex (.seq ey (.seq ez (.skip _))))
      have body : BEval R (upBody f) s (1+(1+(m+(4+0)))) z :=
        .no ok' dead (.yes ok'' moreLevel (.seq ev (.seq go (.skip _))))
      have frz : Frame s z :=
        ((fr.trans (Frame.put v 36 _ (by decide) (by decide))).trans
          (Frame.put x 35 _ (by decide) (by decide))).trans (Frame.put y 37 _ (by decide) (by decide))
      obtain ⟨j,w,ew,hj,fw,hw⟩ := ih (h.frame frz) (by omega : k+1+fuel = l) (by omega : p/2 < n)
        (by simp [z,y,NatState.put]) (by simp [z,NatState.put]) (by simp [z,y,x,NatState.put])
        (by simp [z,y,x,NatState.put,vd]) (by simp [z,y,x,NatState.put,vg])
      have eq : answer f lv n (fuel+1) k p = answer f lv n fuel (k+1) (p/2) := by
        cases f
        · have hh : ¬(p%2=1 ∧ Occ lv n k (p-1)) := miss
          simp [answer,climbR,hh]
        · have hh : ¬(p%2=0 ∧ Occ lv n k (p+1)) := miss
          simp [answer,climb,hh]
      rw [eq]
      exact ⟨_,_,.more ok active body ew,by omega,frz.trans fw,hw⟩
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxHeartbeats 1800000
variable {R n l k p : ℕ} {lv : ℕ → Prop} {s t u : NatState}

def terminate (f : Bool) := Cmd.ifLt 0 (reg 38)
  (cmds [down f,.set 27 (reg 36)]) .skip

def Preserved (s t : NatState) := t.input = s.input ∧ t.output = s.output ∧
  ∀ i, i ≠ 27 → (i < 35 ∨ 41 < i) → t.mem i = s.mem i

theorem terminate_trace (f : Bool) (h : Tree R lv n l s) (ans : Option ℕ)
    (hs : s.mem 27 = n) (fin : Finish f lv n l ans s) :
    Run R (terminate f) s (8*l+3) (fun t => t.mem 27 = ans.getD n ∧ Preserved s t) := by
  have big := h.big;have bn := h.bounded
  rcases fin with ⟨rfl,d⟩|⟨i,q,hi,ho,a,b,c,d,rfl⟩
  · exact ⟨_,_,.no ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
      (by change s.mem 38 ≤ 0;omega) (.skip _),by omega,hs,rfl,rfl,fun _ _ _ => rfl⟩
  · obtain ⟨m,t,et,hm,fr,ht⟩ := down_result f h hi ho a b c
    have lt : result f lv n i q < n := by
      cases f
      · exact (descendR_spec lv n i q ho).2.2.1
      · exact (descend_spec lv n i q ho).2.2.1
    have emit : BEval R (.set 27 (reg 36)) t 1 (t.put 27 (t.mem 36)) :=
      .set ⟨Or.inl (by decide),by omega⟩
    refine ⟨_,_,.yes ⟨by change 0< R;omega,Or.inl (by decide),by omega⟩
      (by change 0 < s.mem 38;omega) (.seq et (.seq emit (.skip _))),
       by omega,by simp [NatState.put,ht],fr.1,fr.2.1,?_⟩
    intro j hj hj'
    simp [NatState.put,Function.update_of_ne hj,fr.2.2 j hj']

theorem continuation (f : Bool) (h : Tree R lv n l s)
    (hp : p < n) (a : s.mem 35 = 0) (b : s.mem 37 = 1) (c : s.mem 36 = p)
    (d : s.mem 38 = 0) (g : s.mem 39 = 1) (hs : s.mem 27 = n) :
    Run R (cmds [up f,terminate f]) s (22*l+8)
      (fun t => t.mem 27 = (answer f lv n l 0 p).getD n ∧ Preserved s t) := by
  obtain ⟨m,t,et,hm,fr,fin⟩ := climb_trace f l h (by omega : 0+l=l) hp a b c d g
  obtain ⟨j,u,eu,hj,hu,pi,po,pf⟩ := terminate_trace f (h.frame fr) _ ((fr.2.2 27 (by omega)).trans hs) fin
  exact ⟨_,_,.seq et (.seq eu (.skip _)),by omega,hu,pi.trans fr.1,po.trans fr.2.1,
    fun i h1 h2 => (pf i h1 h2).trans (fr.2.2 i h2)⟩
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree
open Expr (reg)

theorem catalog_fits (pts : Points) (l b σ : ℕ) (h : BoundedWords (pointWords pts) σ) :
    (catalog pts l b).length < cap σ := by
  have ht := h pts.length (by simp [pointWords])
  have hp : σ + 3 ≤ (σ + 3) ^ 8 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < σ + 3) (by decide : 1 ≤ 8))
  simp only [catalog,xOrder,List.length_mergeSort,List.length_take,List.length_drop,List.length_range,cap]
  omega

theorem erase_seek_args (pts : Points) (l b σ i : ℕ) (s : NatState)
    (h : BoundedWords (pointWords pts) σ) (h25 : (catalog pts l b)[s.mem 25]? = some i)
    (pos : 0 < s.mem 25) :
    let t := s.put 26 (s.mem 25-1)
    BEval (cap σ) (.set 26 (reg 25-1)) s 1 t ∧
    t.mem 26 < (catalog pts l b).length ∧ t.mem 26 < cap σ := by
  have lt := (List.getElem?_eq_some_iff.mp h25).choose
  have bound := catalog_fits pts l b σ h
  refine ⟨.set ⟨⟨Or.inl (by decide),by omega⟩,by change 1 < cap σ;omega⟩,?_,?_⟩ <;>
    simp [NatState.put] <;> omega

theorem report_seek_args (pts : Points) (l b σ : ℕ) (s : NatState)
    (h : BoundedWords (pointWords pts) σ)
    (h28 : s.mem 28 ≤ (catalog pts l b).length) :
    let t := s.put 26 (s.mem 28)
    BEval (cap σ) (.set 26 (reg 28)) s 1 t ∧
    t.mem 26 ≤ (catalog pts l b).length ∧ t.mem 26 < cap σ := by
  have bound := catalog_fits pts l b σ h
  refine ⟨.set ⟨Or.inl (by decide),by omega⟩,?_,?_⟩ <;> simp [NatState.put] <;> omega

theorem seek_past_end (f : Bool) (R : ℕ) (s : NatState)
    (h : s.mem 14 ≤ s.mem 26) (h26 : s.mem 26 < R) :
    BEval R (seekSlot f) s 2 (s.put 27 (s.mem 14)) := by
  let t := s.put 27 (s.mem 14)
  have e : BEval R (.set 27 (reg 14)) s 1 t := .set ⟨Or.inl (by decide), by omega⟩
  have hok : (reg 26).small R t.mem ∧ (reg 14).small R t.mem := by
    exact ⟨⟨Or.inl (by decide),by simp [t,NatState.put];omega⟩,
      ⟨Or.inl (by decide),by simp [t,NatState.put];omega⟩⟩
  have ht : (reg 14).eval t.mem ≤ (reg 26).eval t.mem := by
    simpa [Expr.eval,t,NatState.put] using h
  exact .seq e (.seq (.no hok ht (.skip _)) (.skip _))

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxHeartbeats 1200000

theorem seek_immediate (f : Bool) (R : ℕ) (s : NatState)
    (big : 128 < R) (h12 : s.mem 12 < R) (h13 : s.mem 13 < R)
    (h14 : s.mem 14 < R) (inside : s.mem 26 < s.mem 14)
    (live : s.mem (addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26))) = 1) :
    ∃ t, BEval R (seekSlot f) s 14 t ∧ t.mem 27 = s.mem 26 ∧
      t.input = s.input ∧ t.output = s.output ∧
      ∀ j, j ≠ 27 → (j < 35 ∨ 41 < j) → t.mem j = s.mem j := by
  let a := s.put 27 (s.mem 14)
  let b := a.put 35 0
  let c := b.put 36 (s.mem 26)
  let d := c.put 37 1
  let q := table 6 (reg 12) (reg 13) (.bin .pair 0 (reg 26))
  let e := d.put 38 1
  let g := e.put 39 1
  let j := g.put 39 0
  have z : Expr.small R s.mem 0 := by change 0 < R; omega
  have qs : q.small R d.mem ∧ q.eval d.mem = 1 := by
    have he : (address 6 (reg 12) (reg 13) (.bin .pair 0 (reg 26))).eval d.mem =
        addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26)) := by
      change addr 6 (d.mem 12) (d.mem 13) (Nat.pair 0 (d.mem 26)) = _
      simp [d,c,b,a,NatState.put]
    have hv : q.eval d.mem = 1 := by
      change d.mem ((address 6 (reg 12) (reg 13) (.bin .pair 0 (reg 26))).eval d.mem) = 1
      rw [he]
      have h : 128 ≤ addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26)) := Nat.le_add_right _ _
      simp (disch := omega) [a,b,c,d,NatState.put,Function.update_of_ne,live]
    refine ⟨⟨?_,?_,show q.eval d.mem < R by rw [hv];omega⟩,hv⟩
    · change 128 < R ∧ 6 < R ∧ (Outside 64 12 ∧ d.mem 12 < R) ∧
        (Outside 64 13 ∧ d.mem 13 < R) ∧ 0 < R ∧ Outside 64 26 ∧ d.mem 26 < R
      simp [d,c,b,a,NatState.put,Outside] <;> omega
    · rw [he]; exact Or.inr (Nat.le_add_right _ _)
  have store : BEval R (.set 38 q) d 1 e := by
    have h : BEval R (.set 38 q) d 1 (d.put 38 (q.eval d.mem)) := .set qs.1
    rw [qs.2] at h;exact h
  have init : BEval R (.set 27 (reg 14)) s 1 a := .set ⟨Or.inl (by decide),h14⟩
  have test : (reg 26).eval a.mem < (reg 14).eval a.mem := by simpa [Expr.eval,a,NatState.put] using inside
  have set36 : BEval R (.set 36 (reg 26)) b 1 c := by
    have eq : (reg 26).eval b.mem = s.mem 26 := by simp [Expr.eval,b,a,NatState.put]
    unfold c;rw [← eq]
    exact .set ⟨Or.inl (by decide),by simp [b,a,NatState.put];omega⟩
  have last : BEval R (.set 27 (reg 36)) j 1 (j.put 27 (s.mem 26)) := by
    have eq : (reg 36).eval j.mem = s.mem 26 := by simp [Expr.eval,j,g,e,d,c,NatState.put]
    rw [← eq]
    exact .set ⟨Or.inl (by decide),by simp [j,g,e,d,c,NatState.put];omega⟩
  have set35 : BEval R (.set 35 0) a 1 b := .set (by change 0 < R;omega)
  have set37 : BEval R (.set 37 1) c 1 d := .set (by change 1 < R;omega)
  have set39 : BEval R (.set 39 1) e 1 g := .set (by change 1 < R;omega)
  have done : BEval R (.set 39 0) g 1 j := .set (by change 0 < R;omega)
  refine ⟨j.put 27 (s.mem 26),?_,by simp [NatState.put],rfl,rfl,?_⟩
  · refine .seq init (.seq (.yes ?_ test
        (.seq set35 (.seq set36 (.seq set37 (.seq store (.seq set39
          (.seq (.more ?_ ?_ (.yes ?_ ?_ done) (.stop ?_ ?_))
            (.seq (.yes ?_ ?_ (.seq (.stop ?_ ?_) (.seq last (.skip _)))) (.skip _))))))))) (.skip _))
    all_goals simp [Expr.eval,Expr.small,Outside,NatState.put,a,b,c,d,e,g,j] <;> omega
  · intro k hk hb
    simp (disch := omega) [NatState.put,a,b,c,d,e,g,j,Function.update_of_ne]

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {R n l k p : ℕ} {lv : ℕ → Prop} {s t u : NatState}

theorem dead_start (f : Bool) (h : Tree R lv n l s) (inside : s.mem 26 < n)
    (dead : ¬Occ lv n 0 (s.mem 26)) :
    Run R (seekSlot f) s (22*l+15)
      (fun t => t.mem 27 = (answer f lv n l 0 (s.mem 26)).getD n ∧ Preserved s t) := by
  have big := h.big
  have h12 := h.level.trans_lt h.tall
  have h13 := h.block
  have bn := h.bounded
  have len := h.len
  have h14 : s.mem 14 < R := by omega
  have live : s.mem (addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26))) = 0 := by
    rw [h.level,h.bits 0 (by omega) _ (by simpa using inside),if_neg dead]
  let a := s.put 27 (s.mem 14)
  let b := a.put 35 0
  let c := b.put 36 (s.mem 26)
  let d := c.put 37 1
  let q := table 6 (reg 12) (reg 13) (.bin .pair 0 (reg 26))
  let e := d.put 38 0
  let g := e.put 39 1
  let j := g.put 39 0
  have z : Expr.small R s.mem 0 := by change 0 < R; omega
  have qs : q.small R d.mem ∧ q.eval d.mem = 0 := by
    have he : (address 6 (reg 12) (reg 13) (.bin .pair 0 (reg 26))).eval d.mem =
        addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26)) := by
      change addr 6 (d.mem 12) (d.mem 13) (Nat.pair 0 (d.mem 26)) = _
      simp [d,c,b,a,NatState.put]
    have hv : q.eval d.mem = 0 := by
      change d.mem ((address 6 (reg 12) (reg 13) (.bin .pair 0 (reg 26))).eval d.mem) = 0
      rw [he]
      have h : 128 ≤ addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26)) := Nat.le_add_right _ _
      simp (disch := omega) [a,b,c,d,NatState.put,Function.update_of_ne,live]
    refine ⟨⟨?_,?_,show q.eval d.mem < R by rw [hv];omega⟩,hv⟩
    · change 128 < R ∧ 6 < R ∧ (Outside 64 12 ∧ d.mem 12 < R) ∧
        (Outside 64 13 ∧ d.mem 13 < R) ∧ 0 < R ∧ Outside 64 26 ∧ d.mem 26 < R
      simp [d,c,b,a,NatState.put,Outside] <;> omega
    · rw [he]; exact Or.inr (Nat.le_add_right _ _)
  have store : BEval R (.set 38 q) d 1 e := by
    have h : BEval R (.set 38 q) d 1 (d.put 38 (q.eval d.mem)) := .set qs.1
    rw [qs.2] at h;exact h
  have init : BEval R (.set 27 (reg 14)) s 1 a := .set ⟨Or.inl (by decide),h14⟩
  have test : (reg 26).eval a.mem < (reg 14).eval a.mem := by simpa [Expr.eval,a,NatState.put,len] using inside
  have set36 : BEval R (.set 36 (reg 26)) b 1 c := by
    have eq : (reg 26).eval b.mem = s.mem 26 := by simp [Expr.eval,b,a,NatState.put]
    unfold c;rw [← eq]
    exact .set ⟨Or.inl (by decide),by simp [b,a,NatState.put];omega⟩
  have set35 : BEval R (.set 35 0) a 1 b := .set (by change 0 < R;omega)
  have set37 : BEval R (.set 37 1) c 1 d := .set (by change 1 < R;omega)
  have set39 : BEval R (.set 39 1) e 1 g := .set (by change 1 < R;omega)
  have preserved : Preserved s g := by
    refine ⟨rfl,rfl,?_⟩
    intro i h1 h2
    simp (disch := omega) [a,b,c,d,e,g,NatState.put,Function.update_of_ne]
  have hg : Tree R lv n l g := by
    refine ⟨h.big,h.tall,h.wide,h.bounded,?_,?_,?_,?_⟩
    · rw [preserved.2.2 12 (by decide) (by omega)];exact h.level
    · rw [preserved.2.2 13 (by decide) (by omega)];exact h.block
    · rw [preserved.2.2 14 (by decide) (by omega)];exact h.len
    · intro i hi j hj
      rw [preserved.2.2 13 (by decide) (by omega),preserved.2.2 _ (by unfold addr;omega)
        (by right;unfold addr;omega),h.bits i hi j hj]
  obtain ⟨m,t,ht,hm,ret,pi,po,pf⟩ := continuation f hg inside
    (by simp [g,e,d,c,b,NatState.put]) (by simp [g,e,d,NatState.put])
    (by simp [g,e,d,c,NatState.put]) (by simp [g,e,NatState.put])
    (by simp [g,NatState.put]) (by simp [g,e,d,c,b,a,NatState.put,len])
  have ok : (reg 26).small R a.mem ∧ (reg 14).small R a.mem := by
    simp [Expr.small,Outside,a,NatState.put];omega
  have body := Executes.seq set35 (Executes.seq set36 (Executes.seq set37
    (Executes.seq store (Executes.seq set39 ht))))
  refine ⟨1+((1+(1+(1+(1+(1+(1+m))))))+0),t,?_,?_,ret,pi.trans preserved.1,po.trans preserved.2.1,
    fun i hi hj => (pf i hi hj).trans (preserved.2.2 i hi hj)⟩
  · cases f <;> exact .seq init (.seq (.yes ok test body) (.skip _))
  · omega

noncomputable def expected (f : Bool) (lv : ℕ → Prop) (n l p : ℕ) :=
  if f then seekFwd lv n l p else seekBwd lv n l p

theorem seek_trace (f : Bool) (h : Tree R lv n l s) (inside : s.mem 26 < n) :
    Run R (seekSlot f) s (22*l+15)
      (fun t => t.mem 27 = (expected f lv n l (s.mem 26)).getD n ∧ Preserved s t) := by
  by_cases o : Occ lv n 0 (s.mem 26)
  · have bit : s.mem (addr 6 (s.mem 12) (s.mem 13) (Nat.pair 0 (s.mem 26))) = 1 := by
      rw [h.level,h.bits 0 (by omega) _ (by simpa using inside),if_pos o]
    have := h.len; have := h.bounded
    obtain ⟨t,he,eq,fr⟩ := seek_immediate f R s h.big (h.level.trans_lt h.tall) h.block (by omega) (by omega) bit
    exact ⟨14,t,he,by omega,by cases f <;> simp [expected,seekFwd,seekBwd,o,eq],fr⟩
  · have ha : expected f lv n l (s.mem 26) = answer f lv n l 0 (s.mem 26) := by
      cases f <;> simp [expected,answer,seekFwd,seekBwd,o]
    rw [ha];exact dead_start f h inside o
end DynApproxIdx.Main.RangeTree.RAM.Seek

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree

def CatRepr (mem : ℕ → ℕ) (pts : Points) (S : Set ℕ) (l b : ℕ) : Prop :=
  let ids := catalog pts l b
  (∀ s i, ids[s]? = some i →
    mem (addr 3 l b s) = i ∧ mem (addr 4 l b i) = s ∧
      (i ∈ S → mem (addr 5 l b s) = nextLive ids S s)) ∧
  ∀ k ≤ l, ∀ r, r * 2 ^ k < ids.length →
    mem (addr 6 l b (Nat.pair k r)) = occupied ids S k r

theorem Layout_iff_cat (mem : ℕ → ℕ) (pts : Points) (S : Set ℕ) :
    Layout mem pts S ↔
      (mem 4 = pts.length ∧
        (∀ i < pts.length, mem (addr 0 0 0 i) = (point pts i).1 ∧
          mem (addr 1 0 0 i) = (point pts i).2.1) ∧
        (∀ s i, (xOrder pts)[s]? = some i → mem (addr 2 0 0 i) = s)) ∧
      ∀ l ≤ height pts.length, ∀ b, b * 2 ^ l < pts.length → CatRepr mem pts S l b := by
  unfold Layout CatRepr
  constructor
  · rintro ⟨h4, h01, h2, h⟩; exact ⟨⟨h4, h01, h2⟩, h⟩
  · rintro ⟨⟨h4, h01, h2⟩, h⟩; exact ⟨h4, h01, h2, h⟩

open Classical in
noncomputable def erasePost (mem : ℕ → ℕ) (pts : Points) (S : Set ℕ) (l b s0 : ℕ)
    (pred : Option ℕ) : ℕ → ℕ := fun a =>
  if ∃ p, pred = some p ∧ a = addr 5 l b p then mem (addr 5 l b s0)
  else if h : ∃ k, k ≤ l ∧ a = addr 6 l b (Nat.pair k (s0 / 2 ^ k)) then
    occupied (catalog pts l b) (S \ {(catalog pts l b)[s0]?.getD 0}) h.choose
      (s0 / 2 ^ h.choose)
  else mem a

def CatEraseBridge : Prop :=
  ∀ (mem : ℕ → ℕ) (pts : Points) (S : Set ℕ) (l b s0 i : ℕ) (pred : Option ℕ),
    l ≤ height pts.length → b * 2 ^ l < pts.length →
    (catalog pts l b)[s0]? = some i → i ∈ S →
    (∀ p, pred = some p → p < s0 ∧ (∃ j, (catalog pts l b)[p]? = some j ∧ j ∈ S) ∧
        ∀ q, p < q → q < s0 → ∀ j, (catalog pts l b)[q]? = some j → j ∉ S) →
    (pred = none → ∀ q, q < s0 → ∀ j, (catalog pts l b)[q]? = some j → j ∉ S) →
    CatRepr mem pts S l b →
    CatRepr (erasePost mem pts S l b s0 pred) pts (S \ {i}) l b

def SeekSlotTrace (forward : Bool) : Prop := ∃ C : ℕ,
  ∀ (pts : Points) (S : Set ℕ) (l b σ : ℕ) (s : NatState),
    BoundedWords (pointWords pts) σ → l ≤ height pts.length → b * 2 ^ l < pts.length →
    s.mem 12 = l → s.mem 13 = b → s.mem 14 = (catalog pts l b).length →
    s.mem 4 = pts.length → CatRepr s.mem pts S l b →
    ∃ m t, BEval (cap σ) (seekSlot forward) s m t ∧ m ≤ C * (l + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      (∀ j, j ≠ 27 → (j < 35 ∨ 41 < j) → t.mem j = s.mem j) ∧
      (s.mem 26 < (catalog pts l b).length →
        (forward = true → ∀ j, t.mem 27 = j → j < (catalog pts l b).length →
          (∃ i, (catalog pts l b)[j]? = some i ∧ i ∈ S) ∧ s.mem 26 ≤ j ∧
          ∀ q, s.mem 26 ≤ q → q < j → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S) ∧
        (forward = true → t.mem 27 = (catalog pts l b).length →
          ∀ q, s.mem 26 ≤ q → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S) ∧
        (forward = false → ∀ j, t.mem 27 = j → j < (catalog pts l b).length →
          (∃ i, (catalog pts l b)[j]? = some i ∧ i ∈ S) ∧ j ≤ s.mem 26 ∧
          ∀ q, j < q → q ≤ s.mem 26 → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S) ∧
        (forward = false → t.mem 27 = (catalog pts l b).length →
          ∀ q, q ≤ s.mem 26 → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S))

def EraseSlotTrace : Prop := ∃ C : ℕ,
  ∀ (pts : Points) (S : Set ℕ) (l b σ i : ℕ) (s : NatState),
    BoundedWords (pointWords pts) σ → l ≤ height pts.length → b * 2 ^ l < pts.length →
    s.mem 12 = l → s.mem 13 = b → s.mem 14 = (catalog pts l b).length →
    s.mem 4 = pts.length → i ∈ S → (catalog pts l b)[s.mem 25]? = some i →
    CatRepr s.mem pts S l b →
    ∃ m t, BEval (cap σ) eraseSlot s m t ∧ m ≤ C * (l + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      CatRepr t.mem pts (S \ {i}) l b ∧
      (∀ a, (∀ f ≥ 3, ∀ s', a ≠ addr f l b s') → (a < 25 ∨ 41 < a) → t.mem a = s.mem a)

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Classical
set_option maxHeartbeats 1500000

theorem tree_of_catalog (pts : Points) (S : Set ℕ) (l b σ : ℕ) (s : NatState)
    (hw : BoundedWords (pointWords pts) σ) (hl : l ≤ height pts.length)
    (hb : b * 2^l < pts.length) (h12 : s.mem 12 = l) (h13 : s.mem 13 = b)
    (h14 : s.mem 14 = (catalog pts l b).length) (hc : CatRepr s.mem pts S l b) :
    Tree (cap σ) (SlotLive (catalog pts l b) S) (catalog pts l b).length l s := by
  have hσ := hw pts.length (by simp [pointWords])
  have hh : height pts.length ≤ pts.length := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_two_pow_self (n:=pts.length)
    omega
  have pw : 2^l ≤ 2 * pts.length := by
    by_cases h : 1 < pts.length
    · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      have hpos := Nat.clog_pos (by decide : 1 < 2) h
      simp only [height,max_eq_right (by omega : 1 ≤ pts.length)] at hl
      have he := Nat.pow_le_pow_right (by decide : 0 < 2)
        (hl.trans (Nat.succ_pred_eq_of_pos hpos).symm.le : l ≤ (Nat.clog 2 pts.length).pred + 1)
      rw [pow_succ] at he
      omega
    · rw [show l=0 by simp [height,max_eq_left (by omega : pts.length ≤ 1)] at hl;omega];simp;omega
  have hsmall : 2 * σ + 2 < cap σ := by
    have h2 := Nat.pow_le_pow_right (by omega : 0 < σ+3) (by decide : 2 ≤ 8)
    unfold cap
    nlinarith
  have hbig : 128 < cap σ := lt_of_lt_of_le (by decide : 128 < (3 : ℕ)^8)
    (Nat.pow_le_pow_left (by omega) 8)
  have hsize : (catalog pts l b).length ≤ pts.length := by
    simp only [catalog,xOrder,List.length_mergeSort,List.length_take,List.length_drop,List.length_range]
    omega
  have := Nat.le_mul_of_pos_right b (Nat.two_pow_pos l)
  refine ⟨hbig,by omega,by omega,by omega,h12,by omega,h14,?_⟩
  intro k hk p hp
  rw [h13,hc.2 k hk p hp]
  have iff1 := occupied_iff (catalog pts l b) S k p
  by_cases occ : Occ (SlotLive (catalog pts l b) S) (catalog pts l b).length k p
  · rw [if_pos occ];exact iff1.mpr occ
  · rw [if_neg occ];have hn := mt iff1.mp occ
    unfold occupied at hn ⊢
    split <;> simp_all

theorem bounded_seek (forward : Bool) : ∃ C : ℕ,
  ∀ (pts : Points) (S : Set ℕ) (l b σ : ℕ) (s : NatState),
    BoundedWords (pointWords pts) σ → l ≤ height pts.length → b * 2 ^ l < pts.length →
    s.mem 12 = l → s.mem 13 = b → s.mem 14 = (catalog pts l b).length →
    s.mem 4 = pts.length → s.mem 26 < cap σ → CatRepr s.mem pts S l b →
    ∃ m t, BEval (cap σ) (seekSlot forward) s m t ∧ m ≤ C * (l + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      (∀ j, j ≠ 27 → (j < 35 ∨ 41 < j) → t.mem j = s.mem j) ∧
      (s.mem 26 < (catalog pts l b).length →
        (forward = true → ∀ j, t.mem 27 = j → j < (catalog pts l b).length →
          (∃ i, (catalog pts l b)[j]? = some i ∧ i ∈ S) ∧ s.mem 26 ≤ j ∧
          ∀ q, s.mem 26 ≤ q → q < j → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S) ∧
        (forward = true → t.mem 27 = (catalog pts l b).length →
          ∀ q, s.mem 26 ≤ q → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S) ∧
        (forward = false → ∀ j, t.mem 27 = j → j < (catalog pts l b).length →
          (∃ i, (catalog pts l b)[j]? = some i ∧ i ∈ S) ∧ j ≤ s.mem 26 ∧
          ∀ q, j < q → q ≤ s.mem 26 → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S) ∧
        (forward = false → t.mem 27 = (catalog pts l b).length →
          ∀ q, q ≤ s.mem 26 → ∀ i, (catalog pts l b)[q]? = some i → i ∉ S))
    := by
  refine ⟨22,?_⟩
  intro pts S l b σ s hw hl hb h12 h13 h14 _ h26 hc
  have h := tree_of_catalog pts S l b σ s hw hl hb h12 h13 h14 hc
  let ids:=catalog pts l b
  have hn : ids.length ≤ 2^l := by
    simp only [ids,catalog,List.length_mergeSort,List.length_take]
    exact min_le_left _ _
  by_cases hlt : s.mem 26 < ids.length
  · obtain ⟨m,t,he,hm,ret,pi,po,pf⟩ := seek_trace forward h hlt
    refine ⟨m,t,he,by omega,pi,po,pf,?_⟩
    intro _
    cases forward
    · obtain ⟨hit,miss⟩ := seekBwd_correct (SlotLive ids S) ids.length l _ hlt hn
      change t.mem 27 = (seekBwd (SlotLive ids S) ids.length l (s.mem 26)).getD ids.length at ret
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro _ j eq hj
        cases hh : seekBwd (SlotLive ids S) ids.length l (s.mem 26) with
        | none =>
          rw [hh,Option.getD_none] at ret
          exact ((ne_of_lt hj) (eq.symm.trans ret)).elim
        | some v =>
          rw [hh,Option.getD_some] at ret
          have ev : j=v := eq.symm.trans ret
          rw [← ev] at hh
          obtain ⟨le,_,live,gap⟩ := hit _ hh
          exact ⟨live,le,fun q hq hq' i hi hs => gap q hq hq' ⟨i,hi,hs⟩⟩
      · intro _ eq q hq i hi hs
        cases hh : seekBwd (SlotLive ids S) ids.length l (s.mem 26) with
        | none => exact miss hh q hq ⟨i,hi,hs⟩
        | some v =>
          rw [hh,Option.getD_some] at ret
          exact (ne_of_lt (hit v hh).2.1) (ret.symm.trans eq)
    · obtain ⟨hit,miss⟩ := seekFwd_correct (SlotLive ids S) ids.length l _ hlt hn
      change t.mem 27 = (seekFwd (SlotLive ids S) ids.length l (s.mem 26)).getD ids.length at ret
      refine ⟨?_, ?_, by simp, by simp⟩
      · intro _ j eq hj
        cases hh : seekFwd (SlotLive ids S) ids.length l (s.mem 26) with
        | none =>
          rw [hh,Option.getD_none] at ret
          exact ((ne_of_lt hj) (eq.symm.trans ret)).elim
        | some v =>
          rw [hh,Option.getD_some] at ret
          have ev : j=v := eq.symm.trans ret
          rw [← ev] at hh
          obtain ⟨le,_,live,gap⟩ := hit _ hh
          exact ⟨live,le,fun q hq hq' i hi hs => gap q hq hq' (hq'.trans hj) ⟨i,hi,hs⟩⟩
      · intro _ eq q hq i hi hs
        cases hh : seekFwd (SlotLive ids S) ids.length l (s.mem 26) with
        | none => exact miss hh q hq (List.getElem?_eq_some_iff.mp hi).choose ⟨i,hi,hs⟩
        | some v =>
          rw [hh,Option.getD_some] at ret
          exact (ne_of_lt (hit v hh).2.1) (ret.symm.trans eq)
  · have hge : s.mem 14 ≤ s.mem 26 := h14.trans_le (le_of_not_gt hlt)
    exact ⟨2,_,seek_past_end forward _ s hge h26,by omega,rfl,rfl,fun j hj _=>Function.update_of_ne hj _ _,fun bad=>(hlt bad).elim⟩
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical

noncomputable def callAns (f : Bool) (lv : ℕ → Prop) (n l p : ℕ) :=
  if p < n then (expected f lv n l p).getD n else n

theorem call_trace {R n l p : ℕ} {lv : ℕ → Prop} {s : NatState}
    (f : Bool) (e : Expr) (h : Tree R lv n l s)
    (init : BEval R (.set 26 e) s 1 (s.put 26 p)) (hp : p ≤ n) :
    Run R (.seq (.set 26 e) (seekSlot f)) s (22*l+16)
      (fun t => t.mem 27 = callAns f lv n l p ∧ Preserved (s.put 26 p) t) := by
  let u := s.put 26 p
  have hu : Tree R lv n l u := by
    refine ⟨h.big,h.tall,h.wide,h.bounded,?_,?_,?_,?_⟩
    · simpa [u,NatState.put] using h.level
    · simpa [u,NatState.put] using h.block
    · simpa [u,NatState.put] using h.len
    · intro k hk q hq
      have ne : addr 6 l (s.mem 13) (Nat.pair k q) ≠ 26 := by unfold addr;omega
      simpa [u,NatState.put,ne] using h.bits k hk q hq
  have up : u.mem 26 = p := by simp [u,NatState.put]
  by_cases hi : p < n
  · obtain ⟨m,t,he,hm,ret,fr⟩ := seek_trace f hu (up.trans_lt hi)
    exact ⟨_,t,.seq init he,by omega,by simpa [callAns,hi,up] using ret,fr⟩
  · have len := hu.len
    have bn := hu.bounded
    have tr := seek_past_end f R u (by omega) (by omega)
    refine ⟨_,_,.seq init tr,by omega,?_,rfl,rfl,fun j hj _ => Function.update_of_ne hj _ _⟩
    simp [NatState.put,callAns,hi,len]
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM.Seek
open DynApproxIdx.Main.RangeTree
open Expr (reg)
theorem erase_call_trace (pts : Points) (S : Set ℕ) (l b σ i : ℕ) (s : NatState)
    (hw : BoundedWords (pointWords pts) σ) (hl : l ≤ height pts.length)
    (hb : b * 2^l < pts.length) (h12 : s.mem 12 = l) (h13 : s.mem 13 = b)
    (h14 : s.mem 14 = (catalog pts l b).length) (hc : CatRepr s.mem pts S l b)
    (hs : (catalog pts l b)[s.mem 25]? = some i) (pos : 0 < s.mem 25) :
    Run (cap σ) (.seq (.set 26 (reg 25-1)) (seekSlot false)) s (22*l+16)
      (fun t => t.mem 27 = callAns false (SlotLive (catalog pts l b) S) (catalog pts l b).length l (s.mem 25-1) ∧
        Preserved (s.put 26 (s.mem 25-1)) t) := by
  have h := tree_of_catalog pts S l b σ s hw hl hb h12 h13 h14 hc
  have init := erase_seek_args pts l b σ i s hw hs pos
  exact call_trace false _ h init.1 (by simpa [NatState.put] using init.2.1.le)

theorem report_call_trace (pts : Points) (S : Set ℕ) (l b σ  : ℕ) (s : NatState)
    (hw : BoundedWords (pointWords pts) σ) (hl : l ≤ height pts.length)
    (hb : b * 2^l < pts.length) (h12 : s.mem 12 = l) (h13 : s.mem 13 = b)
    (h14 : s.mem 14 = (catalog pts l b).length) (hc : CatRepr s.mem pts S l b)
    (limit : s.mem 28 ≤ (catalog pts l b).length) :
    Run (cap σ) (.seq (.set 26 (reg 28)) (seekSlot true)) s (22*l+16)
      (fun t => t.mem 27 = callAns true (SlotLive (catalog pts l b) S) (catalog pts l b).length l (s.mem 28) ∧
        Preserved (s.put 26 (s.mem 28)) t) := by
  have h := tree_of_catalog pts S l b σ s hw hl hb h12 h13 h14 hc
  have init := report_seek_args pts l b σ s hw limit
  exact call_trace true _ h init.1 limit
end DynApproxIdx.Main.RangeTree.RAM.Seek
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree
open Classical

theorem catalog_nodup (pts : Points) (l b : ℕ) : (catalog pts l b).Nodup := by
  unfold catalog xOrder
  rw [List.nodup_mergeSort]
  apply List.Nodup.sublist (List.take_sublist _ _)
  apply List.Nodup.sublist (List.drop_sublist _ _)
  rw [List.nodup_mergeSort]
  exact List.nodup_range

theorem first_at {S : Set ℕ} {i : ℕ} (hi : i ∈ S) (xs : List ℕ)
    (nd : xs.Nodup) (n : ℕ) (h : xs[n]? = some i) :
    fst S xs = i+1 ↔ ∀ q < n, ∀ j, xs[q]? = some j → j ∉ S := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨nh, nt⟩ := List.nodup_cons.mp nd
    cases n with
    | zero =>
      simp at h
      subst x
      simp [fst, hi]
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      have hne : x ≠ i := by
        rintro rfl
        exact nh (List.mem_iff_getElem?.mpr ⟨n,h⟩)
      by_cases hx : x ∈ S
      · have e : fst S (x::xs) = x+1 := by simp [fst,hx]
        constructor
        · intro he; exact (hne (Nat.succ.inj (e.symm.trans he))).elim
        · intro he; exact (he 0 (by omega) x rfl hx).elim
      · have e : fst S (x::xs) = fst S xs := by simp [fst,hx]
        rw [e, ih nt n h]
        constructor
        · intro hh q hq j hj
          cases q with
          | zero => simp at hj; subst j; exact hx
          | succ q => exact hh q (by omega) j hj
        · intro hh q hq j hj
          exact hh (q+1) (by omega) j hj

theorem thread_target {ids : List ℕ} {S : Set ℕ} {i s t : ℕ}
    (nd : ids.Nodup) (hs : ids[s]? = some i) (hi : i ∈ S) :
    nextLive ids S t = i+1 ↔ t < s ∧ ∀ q, t < q → q < s → ∀ j, ids[q]? = some j → j ∉ S := by
  rw [nextLive_eq_fst]
  by_cases ht : t < s
  · have hs' : (ids.drop (t+1))[s-(t+1)]? = some i := by
      rw [List.getElem?_drop, Nat.add_sub_of_le (by omega : t+1 ≤ s), hs]
    rw [first_at hi _ (nd.sublist (List.drop_sublist _ _)) _ hs']
    constructor
    · intro h
      refine ⟨ht, ?_⟩
      intro q hq hqs j hj
      apply h (q-(t+1)) (by omega) j
      rw [List.getElem?_drop, Nat.add_sub_of_le (by omega : t+1 ≤ q), hj]
    · rintro ⟨_, h⟩ q hq j hj
      rw [List.getElem?_drop] at hj
      exact h _ (by omega) (by omega) j hj
  · simp only [ht, false_and, iff_false]
    intro hf
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (fst_pos hf)
    rw [List.getElem?_drop] at hm
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hm
    obtain ⟨_, he'⟩ := List.getElem?_eq_some_iff.mp hs
    have := (List.Nodup.getElem_inj_iff nd).mp (he.trans he'.symm)
    omega

theorem catEraseBridge : CatEraseBridge := by
  intro mem pts S l b s0 i pred _ _ hs hi predSome predNone h
  have nd := catalog_nodup pts l b
  obtain ⟨slots, bits⟩ := h
  constructor
  · intro t j hj
    obtain ⟨h3,h4,h5⟩ := slots t j hj
    refine ⟨?_,?_,?_⟩
    · simpa [erasePost,addr,Nat.pair_eq_pair] using h3
    · simpa [erasePost,addr,Nat.pair_eq_pair] using h4
    intro live
    have hne : t ≠ s0 := by
      rintro rfl
      rw [hj] at hs
      exact live.2 (Option.some.inj hs)
    have hp : pred = some t ↔ nextLive (catalog pts l b) S t = i + 1 := by
      rw [thread_target nd hs hi]
      constructor
      · intro ht
        exact ⟨(predSome t ht).1, (predSome t ht).2.2⟩
      · rintro ⟨ht,hgap⟩
        cases e : pred with
        | none => exact (predNone e t ht j hj live.1).elim
        | some p =>
          obtain ⟨hps,⟨u,hu,us⟩,gap⟩ := predSome p e
          rcases lt_trichotomy p t with hpt|hpt|hpt
          · exact (gap t hpt ht j hj live.1).elim
          · exact congrArg some hpt
          · exact (hgap p hpt hps u hu us).elim
    rw [nextLive_erase _ S i s0 t nd hs hi hne]
    have h0 := (slots s0 i hs).2.2 hi
    have ht := h5 live.1
    by_cases hpt : pred = some t
    · rw [if_pos (hp.mp hpt)]
      unfold erasePost
      rw [if_pos ⟨t,hpt,rfl⟩]
      exact h0
    · rw [if_neg (mt hp.mpr hpt)]
      have hn : ¬ ∃ p, pred = some p ∧ addr 5 l b t = addr 5 l b p := by
        simpa [addr,Nat.pair_eq_pair] using hpt
      unfold erasePost
      rw [if_neg hn, dif_neg (by simp [addr,Nat.pair_eq_pair])]
      exact ht
  · intro k hk r hr
    unfold erasePost
    rw [if_neg (by simp [addr,Nat.pair_eq_pair])]
    split
    next h =>
      obtain ⟨_, eq⟩ := h.choose_spec
      have inj : ∀ a z c d, addr 6 l b (Nat.pair a z) = addr 6 l b (Nat.pair c d) → a=c ∧ z=d := by
        simp [addr, Nat.pair_eq_pair]
      obtain ⟨hk', hr'⟩ := inj _ _ _ _ eq
      rw [hs, Option.getD_some]
      exact congrArg₂ (occupied _ _) hk'.symm hr'.symm
    next h =>
      have far : s0 / 2^k ≠ r := by
        intro eq
        exact h ⟨k,hk,by rw [eq]⟩
      rw [bits k hk r hr]
      have iff1 := occupied_iff (catalog pts l b) S k r
      have iff2 := occupied_iff (catalog pts l b) (S \ {i}) k r
      rw [Occ_erase_far _ S i s0 k r nd hs far, ← iff1] at iff2
      unfold occupied at *
      split_ifs at * <;> simp_all

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op
open DynBrooks
def CommandLinkSpec : Prop :=
  ∀ (cmd : Cmd) (_room : cmd.room) (σ w : ℕ)
    (_wide : (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (s t : NatState) (n : ℕ) (_trace : BEval (cap σ) cmd s n t) (P : Program)
    (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w) (_entry : c.pc=pc)
    (_code : At P pc (cmd.emit.code pc)) (_start : Matches s (view c)),
    ∃ k, k ≤ (cmd.emit.size+2)*n ∧ (run P ω c k).pc=pc+cmd.emit.size ∧
      Matches t (view (run P ω c k)) ∧
      (∀ j, j< k → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc < pc+cmd.emit.size ∧
        ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ k, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j

inductive TExec (R : ℕ) (D : Set ℕ) : Cmd → NatState → ℕ → NatState → Prop where
  | skip (s : NatState) : TExec R D .skip s 0 s
  | set {r : ℕ} {e : Expr} {s : NatState} (ok : e.small R s.mem) :
      TExec R D (.set r e) s 1 (s.put r (e.eval s.mem))
  | store {a e : Expr} {s : NatState} (addrOK : a.small R s.mem) (ext : Outside 64 (a.eval s.mem))
      (inD : a.eval s.mem < 64 ∨ a.eval s.mem ∈ D) (ok : e.small R s.mem) :
      TExec R D (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem))
  | read {r : ℕ} {s : NatState} {x : ℕ} {xs : List ℕ} (hx : s.input = x :: xs) (bound : x < R) :
      TExec R D (.read r) s 1 {(s.put r x) with input := xs}
  | write {e : Expr} {s : NatState} (ok : e.small R s.mem) :
      TExec R D (.write e) s 1 {s with output := s.output ++ [e.eval s.mem]}
  | seq {a b : Cmd} {s u t : NatState} {m n : ℕ} (left : TExec R D a s m u)
      (right : TExec R D b u n t) : TExec R D (.seq a b) s (m+n) t
  | yes {a b : Expr} {x y : Cmd} {s : NatState} {n : ℕ} {t : NatState}
      (ok : a.small R s.mem ∧ b.small R s.mem) (test : a.eval s.mem < b.eval s.mem)
      (next : TExec R D x s n t) : TExec R D (.ifLt a b x y) s (1+n) t
  | no {a b : Expr} {x y : Cmd} {s : NatState} {n : ℕ} {t : NatState}
      (ok : a.small R s.mem ∧ b.small R s.mem) (test : b.eval s.mem ≤ a.eval s.mem)
      (next : TExec R D y s n t) : TExec R D (.ifLt a b x y) s (1+n) t
  | stop {a b : Expr} {x : Cmd} {s : NatState} (ok : a.small R s.mem ∧ b.small R s.mem)
      (test : b.eval s.mem ≤ a.eval s.mem) : TExec R D (.whileLt a b x) s 1 s
  | more {a b : Expr} {x : Cmd} {s u t : NatState} {m n : ℕ}
      (ok : a.small R s.mem ∧ b.small R s.mem) (test : a.eval s.mem < b.eval s.mem)
      (body : TExec R D x s m u) (rest : TExec R D (.whileLt a b x) u n t) :
      TExec R D (.whileLt a b x) s (1+m+n) t

theorem TExec.toBEval {R : ℕ} {D : Set ℕ} {cmd : Cmd} {s : NatState} {n : ℕ} {t : NatState}
    (h : TExec R D cmd s n t) : BEval R cmd s n t := by
  induction h with
  | skip s => exact Executes.skip s
  | set ok => exact Executes.set ok
  | store addrOK ext _ ok => exact Executes.store addrOK ext ok
  | read hx bound => exact Executes.read hx bound
  | write ok => exact Executes.write ok
  | seq _ _ il ir => exact Executes.seq il ir
  | yes ok test _ ih => exact Executes.yes ok test ih
  | no ok test _ ih => exact Executes.no ok test ih
  | stop ok test => exact Executes.stop ok test
  | more ok test _ _ ib ir => exact Executes.more ok test ib ir

def TracedLinkSpec : Prop :=
  ∀ (cmd : Cmd) (_room : cmd.room) (σ w : ℕ)
    (_wide : (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w) (D : Set ℕ)
    (s t : NatState) (n : ℕ) (_trace : TExec (cap σ) D cmd s n t) (P : Program)
    (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w) (_entry : c.pc=pc)
    (_code : At P pc (cmd.emit.code pc)) (_start : Matches s (view c)),
    ∃ k, k ≤ (cmd.emit.size+2)*n ∧ (run P ω c k).pc=pc+cmd.emit.size ∧
      Matches t (view (run P ω c k)) ∧
      (∀ j, j< k → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc < pc+cmd.emit.size ∧
        ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ k, (run P ω c j).coinPos=c.coinPos ∧
        ∀ a, 128 ≤ a → a ∉ D → (run P ω c j).mem a = c.mem a

def StoreFree : Cmd → Prop
  | .store _ _ => False
  | .seq x y => StoreFree x ∧ StoreFree y
  | .ifLt _ _ x y => StoreFree x ∧ StoreFree y
  | .whileLt _ _ x => StoreFree x
  | _ => True

theorem texec_of_beval_storefree {R : ℕ} (D : Set ℕ) {cmd : Cmd} {s : NatState} {n : ℕ}
    {t : NatState} (h : BEval R cmd s n t) : StoreFree cmd → TExec R D cmd s n t := by
  induction h with
  | skip s => intro _; exact TExec.skip s
  | set ok => intro _; exact TExec.set ok
  | store _ _ _ => intro hs; exact (hs : False).elim
  | read hx bound => intro _; exact TExec.read hx bound
  | write ok => intro _; exact TExec.write ok
  | seq _ _ il ir => intro hs; exact TExec.seq (il hs.1) (ir hs.2)
  | yes ok test _ ih => intro hs; exact TExec.yes ok test (ih hs.1)
  | no ok test _ ih => intro hs; exact TExec.no ok test (ih hs.2)
  | stop ok test => intro _; exact TExec.stop ok test
  | more ok test _ _ ib ir => intro hs; exact TExec.more ok test (ib hs) (ir hs)

end DynApproxIdx.Main.IndexEntry.QueryRecovery
open DynApproxIdx.Main.IndexEntry.QueryRecovery
namespace DynApproxIdx.Main.RangeTree.RAM.Delete
abbrev DRun (D : Set ℕ) (R : ℕ) (c : Cmd) (s : NatState) (B : ℕ) (P : NatState → Prop) :=
  ∃ n t, TExec R D c s n t ∧ n ≤ B ∧ P t
def Allowed (D : Set ℕ) (pts : Points) (S : Set ℕ) (i : ℕ) :=
  ∀ l ≤ height pts.length, ∀ b, b*2^l< pts.length →
  ∀ j, (catalog pts l b)[j]?=some i →
   (∀ r ≤ l, addr 6 l b (Nat.pair r (j/2^r)) ∈ D) ∧
   (∀ p, p< j → SlotLive (catalog pts l b) S p → nextLive (catalog pts l b) S p=i+1 → addr 5 l b p ∈ D)
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2000000

def nodeAddr (l b j k : ℕ) := addr 6 l b (Nat.pair k (j / 2^k))
def storeBit := setTable 6 (reg 12) (reg 13) (.bin .pair (reg 35) (reg 36)) (reg 38)
def findSibling := Cmd.ifLt (reg 36%2) 1 (.set 40 (reg 36+1)) (.set 40 (reg 36-1))
def fetch := Cmd.ifLt (reg 40*reg 37) (reg 14)
  (.set 38 (table 6 (reg 12) (reg 13) (.bin .pair (reg 35) (reg 40)))) .skip
def update := Cmd.ifLt (reg 35) (reg 12)
  (.ifLt (reg 38) 1 (cmds [findSibling,fetch]) .skip) .skip
def advance := cmds [incr 35,.set 36 (reg 36/2),.set 37 (2*reg 37)]
def loop := Cmd.whileLt (reg 35) (reg 12+1) (.seq storeBit (.seq update advance))
structure AtLevel (R l b j k : ℕ) (ids : List ℕ) (S : Set ℕ) (s : NatState) : Prop where
  big : 128< R
  tall : l+1< R
  wide : 2^l< R
  size : 2*ids.length+2< R
  pos : j < ids.length
  hb : b< R
  lv : s.mem 12=l
  bk : s.mem 13=b
  len : s.mem 14=ids.length
  idx : s.mem 35=k
  node : s.mem 36=j/2^k
  span : s.mem 37=2^k
  bit : k≤ l → s.mem 38=ancBit ids S j k
  sibs : ∀ r, k≤ r → r< l → sib (j/2^r)*2^r < ids.length →
    s.mem (addr 6 l b (Nat.pair r (sib (j/2^r)))) =
      if Occ (SlotLive ids S) ids.length r (sib (j/2^r)) then 1 else 0

variable {R l b j k : ℕ} {ids : List ℕ} {S : Set ℕ} {s : NatState}
theorem anc_small (ids : List ℕ) (S : Set ℕ) (j k : ℕ) : ancBit ids S j k≤1 := by
  cases k <;> rw [ancBit]
  · omega
  · split_ifs <;> omega

theorem store (D : Set ℕ) (allow : nodeAddr l b j k ∈ D) (h : AtLevel R l b j k ids S s) (hk : k≤ l) :
    let t := s.put (nodeAddr l b j k) (ancBit ids S j k)
    TExec R D storeBit s 1 t ∧ AtLevel R l b j k ids S t := by
  have bg := h.big; have tl := h.tall; have bd := h.size; have p := h.pos
  have f := h.hb;have d := Nat.div_le_self j (2^k)
  have sm := anc_small ids S j k
  have ea : (address 6 (reg 12) (reg 13) (.bin .pair (reg 35) (reg 36))).eval s.mem = nodeAddr l b j k := by
    change addr 6 (s.mem 12) (s.mem 13) (Nat.pair (s.mem 35) (s.mem 36)) = _
    rw [h.lv,h.bk,h.idx,h.node];rfl
  have hn : 128≤ nodeAddr l b j k := by unfold nodeAddr addr;omega
  constructor
  · have ev : (reg 38).eval s.mem=ancBit ids S j k := h.bit hk
    rw [←ea,←ev]
    apply TExec.store
    · exact ⟨by change 128< R;omega,by change 6< R;omega,⟨.inl (by decide),h.lv.trans_lt (by omega)⟩,
        ⟨.inl (by decide),h.bk.trans_lt f⟩,⟨.inl (by decide),h.idx.trans_lt (by omega)⟩,.inl (by decide),h.node.trans_lt (by omega)⟩
    · exact .inr (ea.symm ▸ hn)
    · exact .inr (ea.symm ▸ allow)
    · exact ⟨.inl (by decide),(h.bit hk).trans_lt (by omega)⟩
  · refine ⟨bg,tl,h.wide,bd,p,f,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (Function.update_of_ne (by omega : 12≠nodeAddr l b j k) _ _).trans h.lv
    · exact (Function.update_of_ne (by omega : 13≠nodeAddr l b j k) _ _).trans h.bk
    · exact (Function.update_of_ne (by omega : 14≠nodeAddr l b j k) _ _).trans h.len
    · exact (Function.update_of_ne (by omega : 35≠nodeAddr l b j k) _ _).trans h.idx
    · exact (Function.update_of_ne (by omega : 36≠nodeAddr l b j k) _ _).trans h.node
    · exact (Function.update_of_ne (by omega : 37≠nodeAddr l b j k) _ _).trans h.span
    · exact fun _ => (Function.update_of_ne (by omega : 38≠nodeAddr l b j k) _ _).trans (h.bit hk)
    · intro r kr rl inside
      have ne : addr 6 l b (Nat.pair r (sib (j/2^r))) ≠ nodeAddr l b j k := by
        simp [nodeAddr,addr,Nat.pair_eq_pair]
        intro e;subst r;unfold sib;split <;> omega
      exact (Function.update_of_ne ne _ _).trans (h.sibs r kr rl inside)
end DynApproxIdx.Main.RangeTree.RAM.Delete
namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 1800000
variable {R l b j k : ℕ} {ids : List ℕ} {S : Set ℕ} {s : NatState}

def Up (s t : NatState) := Frame s t ∧ t.mem 35=s.mem 35 ∧ t.mem 36=s.mem 36 ∧ t.mem 37=s.mem 37

theorem fetch_trace (D : Set ℕ) (h : AtLevel R l b j k ids S s) (hk : k< l) (zero : s.mem 38=0) :
    DRun D R (cmds [findSibling,fetch]) s 4 (fun t => Up s t ∧ t.mem 38=ancBit ids S j (k+1)) := by
  let p := j/2^k
  let q := sib p
  let u := s.put 40 q
  have bg := h.big;have tl := h.tall;have bd := h.size;have jp := h.pos
  have pl : p≤ j := Nat.div_le_self _ _
  have pn : s.mem 36=p := h.node
  have ql : q< R := by unfold q sib;split <;> omega
  have test : (reg 36%2 : Expr).small R s.mem ∧ (1:Expr).small R s.mem :=
    ⟨⟨⟨.inl (by decide),by omega⟩,by change 2< R;omega⟩,by change 1< R;omega⟩
  have ev : TExec R D findSibling s 2 u := by
    by_cases ep : p%2=0
    · have eq : (reg 36+1 : Expr).eval s.mem=q := by
        change s.mem 36+1=sib p;rw [pn,sib,if_pos ep]
      unfold u;rw [←eq]
      exact .yes test (by change s.mem 36%2<1;omega)
        (.set (e:=reg 36+1) ⟨⟨.inl (by decide),by omega⟩,by change 1< R;omega⟩)
    · have eq : (reg 36-1 : Expr).eval s.mem=q := by
        change s.mem 36-1=sib p;rw [pn,sib,if_neg ep]
      unfold u;rw [←eq]
      exact .no test (by change 1≤ s.mem 36%2;omega)
        (.set (e:=reg 36-1) ⟨⟨.inl (by decide),by omega⟩,by change 1< R;omega⟩)
  have u35 : u.mem 35=k := by simp [u,NatState.put,h.idx]
  have u37 : u.mem 37=2^k := by simp [u,NatState.put,h.span]
  have u40 : u.mem 40=q := by simp [u,NatState.put]
  have u14 : u.mem 14=ids.length := by simp [u,NatState.put,h.len]
  have pow := (Nat.pow_le_pow_right (by decide : 0<2) hk.le).trans_lt h.wide
  have ok : (reg 40*reg 37 : Expr).small R u.mem ∧ (reg 14).small R u.mem :=
    ⟨⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have cmp : (reg 40*reg 37 : Expr).eval u.mem < (reg 14).eval u.mem ↔ q*2^k < ids.length := by
    change u.mem 40*u.mem 37< u.mem 14 ↔ _;rw [u40,u37,u14]
  have bit0 := (h.bit hk.le).symm.trans zero
  have f : Frame s u := Frame.put s 40 _ (by decide) (by decide)
  by_cases inside : q*2^k < ids.length
  · have u12 : u.mem 12=l := by simp [u,NatState.put,h.lv]
    have u13 : u.mem 13=b := by simp [u,NatState.put,h.bk]
    have ea : (address 6 (reg 12) (reg 13) (.bin .pair (reg 35) (reg 40))).eval u.mem =
        addr 6 l b (Nat.pair k q) := by
      change addr 6 (u.mem 12) (u.mem 13) (Nat.pair (u.mem 35) (u.mem 40))=_
      rw [u12,u13,u35,u40]
    have eb : bit.eval u.mem=ancBit ids S j (k+1) := by
      unfold bit table;rw [Expr.eval,ea,ancBit,bit0,if_neg (by decide : ¬(0:ℕ)=1)]
      exact (f.2.2 _ (.inr (by unfold addr;omega))).trans (h.sibs k le_rfl hk inside)
    have sb : bit.small R u.mem := by
      refine ⟨?_,?_,show bit.eval u.mem< R by rw [eb];have := anc_small ids S j (k+1);omega⟩
      · change 128 < R ∧ 6 < R ∧ (Outside 64 12 ∧ u.mem 12 < R) ∧
          (Outside 64 13 ∧ u.mem 13 < R) ∧ (Outside 64 35 ∧ u.mem 35 < R) ∧ Outside 64 40 ∧ u.mem 40 < R
        have := h.hb;simp [Outside] <;> omega
      · rw [ea];exact Or.inr (Nat.le_add_right _ _)
    have move : TExec R D (.set 38 bit) u 1 (u.put 38 (bit.eval u.mem)) := .set sb
    refine ⟨_,_,.seq ev (.seq (.yes ok (cmp.mpr inside) move) (.skip _)),by decide,
      ⟨f.trans (Frame.put _ _ _ (by decide) (by decide)),?_,?_,?_⟩,?_⟩
    all_goals simp [NatState.put,u] at eb ⊢ <;> exact eb
  · have no : ¬ Occ (SlotLive ids S) ids.length k q := by
      rintro ⟨i,h1,_,h2,_⟩;omega
    refine ⟨_,_,.seq ev (.seq (.no ok (le_of_not_gt (mt cmp.mp inside)) (.skip _)) (.skip _)),by decide,
      ⟨f,?_,?_,?_⟩,?_⟩
    all_goals simp [u,NatState.put,ancBit,bit0,zero,show sib (j/2^k)=q from rfl,no]
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2000000
variable {R l b j k : ℕ} {ids : List ℕ} {S : Set ℕ} {s : NatState}

theorem update_trace (D : Set ℕ) (h : AtLevel R l b j k ids S s) (hk : k≤ l) :
    DRun D R update s 6 (fun t => Up s t ∧ (k+1≤ l → t.mem 38=ancBit ids S j (k+1))) := by
  have tl := h.tall;have bg := h.big;have idx := h.idx;have lv := h.lv
  have ok : (reg 35).small R s.mem ∧ (reg 12).small R s.mem :=
    ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have same : Up s s := ⟨.refl _,rfl,rfl,rfl⟩
  by_cases lt : k< l
  · have cmp : (reg 35).eval s.mem < (reg 12).eval s.mem := by change s.mem 35< s.mem 12;omega
    have val := h.bit hk; have sm := anc_small ids S j k
    have ok2 : (reg 38).small R s.mem ∧ (1:Expr).small R s.mem :=
      ⟨⟨.inl (by decide),by omega⟩,by change 1< R;omega⟩
    by_cases zero : s.mem 38=0
    · obtain ⟨m,t,ev,bnd,fr,bits⟩ := fetch_trace D h lt zero
      refine ⟨_,_,.yes ok cmp (.yes ok2 (by change s.mem 38<1;omega) ev),by omega,fr,fun _=>bits⟩
    · refine ⟨_,_,.yes ok cmp (.no ok2 (by change 1≤ s.mem 38;omega) (.skip _)),by decide,same,?_⟩
      intro _
      rw [ancBit,if_pos (by omega : ancBit ids S j k=1)]
      omega
  · exact ⟨_,_,.no ok (by change s.mem 12≤ s.mem 35;omega) (.skip _),by decide,same,by omega⟩

theorem step_trace (D : Set ℕ) (h : AtLevel R l b j k ids S s) (hk : k≤ l) :
    DRun D R (.seq update advance) s 9
      (fun t => Frame s t ∧ AtLevel R l b j (k+1) ids S t) := by
  obtain ⟨m,u,eu,mb,⟨fu,u35,u36,u37⟩,u38⟩ := update_trace D h hk
  have tl := h.tall;have bg := h.big;have pos := h.pos;have sz := h.size
  have pow := (Nat.pow_le_pow_right (by decide : 0<2) hk).trans_lt h.wide
  have d := Nat.div_le_self j (2^k)
  have a := u35.trans h.idx;have c := u36.trans h.node;have e := u37.trans h.span
  let v := u.put 35 (k+1)
  let w := v.put 36 (j/2^(k+1))
  let z := w.put 37 (2^(k+1))
  have ev : TExec R D (incr 35) u 1 v := by
    have ee : (reg 35+1 : Expr).eval u.mem=k+1 := by change u.mem 35+1=_;omega
    unfold v;rw [←ee]
    exact .set ⟨⟨.inl (by decide),by omega⟩,by change 1< R;omega⟩
  have ew : TExec R D (.set 36 (reg 36/2)) v 1 w := by
    have eq : v.mem 36=j/2^k := by simp [v,NatState.put,c]
    have ee : (reg 36/2 : Expr).eval v.mem=j/2^(k+1) := by
      change v.mem 36/2=_;rw [eq,Nat.div_div_eq_div_mul,pow_succ]
    unfold w;rw [←ee]
    exact .set ⟨⟨.inl (by decide),by omega⟩,by change 2< R;omega⟩
  have ez : TExec R D (.set 37 (2*reg 37)) w 1 z := by
    have eq : w.mem 37=2^k := by simp [w,v,NatState.put,e]
    have ee : (2*reg 37 : Expr).eval w.mem=2^(k+1) := by
      change 2*w.mem 37=_;rw [eq,pow_succ']
    unfold z;rw [←ee]
    exact .set ⟨by change 2< R;omega,.inl (by decide),by omega⟩
  have fz : Frame s z := ((fu.trans (Frame.put _ _ _ (by decide) (by decide))).trans
    (Frame.put _ _ _ (by decide) (by decide))).trans (Frame.put _ _ _ (by decide) (by decide))
  refine ⟨_,_,.seq eu (.seq ev (.seq ew (.seq ez (.skip _)))),by omega,fz,
    bg,tl,h.wide,sz,pos,h.hb,(fz.2.2 _ (by decide)).trans h.lv,
    (fz.2.2 _ (by decide)).trans h.bk,(fz.2.2 _ (by decide)).trans h.len,?_,?_,?_,?_,?_⟩
  · simp [z,w,v,NatState.put]
  · simp [z,w,v,NatState.put]
  · simp [z,NatState.put]
  · simpa [z,w,v,NatState.put] using u38
  · intro r kr rl inside
    exact (fz.2.2 _ (.inr (by unfold addr;omega))).trans (h.sibs r (by omega) rl inside)

end DynApproxIdx.Main.RangeTree.RAM.Delete
namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2000000
variable {R l b j k : ℕ} {ids : List ℕ} {S : Set ℕ} {s : NatState}
theorem node_inj (l b j : ℕ) : Function.Injective (nodeAddr l b j) := by
  intro r k eq
  simp [nodeAddr,addr,Nat.pair_eq_pair] at eq
  exact eq.1

theorem loop_trace (D : Set ℕ) (allow : ∀ r ≤ l, nodeAddr l b j r ∈ D) (fuel : ℕ) (h : AtLevel R l b j k ids S s) (hf : k+fuel=l+1) :
    DRun D R loop s (11*fuel+1) (fun t => t.input=s.input ∧ t.output=s.output ∧
      (∀ r, k≤ r → r≤ l → t.mem (nodeAddr l b j r)=ancBit ids S j r) ∧
      (∀ a, (a<35 ∨ 41< a) → (∀ r, k≤ r → r≤ l → a≠nodeAddr l b j r) → t.mem a=s.mem a)) := by
  induction fuel generalizing k s with
  | zero =>
    have tl:=h.tall;have bg:=h.big;have a:=h.idx;have e:=h.lv
    have ok : (reg 35).small R s.mem ∧ (reg 12+1 : Expr).small R s.mem :=
      ⟨⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,by change 1< R;omega⟩
    exact ⟨_,_,.stop ok (by change s.mem 12+1≤ s.mem 35;omega),by decide,rfl,rfl,
      fun _ _ _=>by omega,fun _ _ _=>rfl⟩
  | succ fuel ih =>
    have tl:=h.tall;have bg:=h.big;have a:=h.idx;have e:=h.lv
    have ok : (reg 35).small R s.mem ∧ (reg 12+1 : Expr).small R s.mem :=
      ⟨⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,by change 1< R;omega⟩
    obtain ⟨ev,hv⟩ := store D (allow k (by omega)) h (by omega)
    obtain ⟨m,u,eu,mb,fr,hu⟩ := step_trace D hv (by omega)
    obtain ⟨n,t,et,nb,ti,to',put,keep⟩ := ih hu (by omega)
    refine ⟨_,_,.more ok (by change s.mem 35< s.mem 12+1;omega) (.seq ev eu) et,by omega,
      ti.trans fr.1,to'.trans fr.2.1,?_,?_⟩
    · intro r kr rl
      by_cases eq : r=k
      · subst r
        have hi : 41< nodeAddr l b j k := by unfold nodeAddr addr;omega
        rw [keep _ (.inr hi) (fun r hr _ he => by have := node_inj l b j he;omega),fr.2.2 _ (.inr hi)]
        simp [NatState.put]
      exact put r (by omega) rl
    · intro i far ne
      rw [keep i far (fun r hr rl => ne r (by omega) rl),fr.2.2 i far]
      exact Function.update_of_ne (ne k le_rfl (by omega)) _ _
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 1800000

def PredSpec (ids : List ℕ) (S : Set ℕ) (j : ℕ) (pr : Option ℕ) :=
  (∀ p, pr=some p → p< j ∧ SlotLive ids S p ∧
    ∀ q, p< q → q< j → ∀ i, ids[q]?=some i → i∉S) ∧
  (pr=none → ∀ q, q< j → ∀ i, ids[q]?=some i → i∉S)

def Spliced (l b j : ℕ) (pr : Option ℕ) (s t : NatState) :=
  t.input=s.input ∧ t.output=s.output ∧
  ∀ a, (a<26 ∨ 41< a) → t.mem a =
    if ∃ p, pr=some p ∧ a=addr 5 l b p then s.mem (addr 5 l b j) else s.mem a

def spliceWrite := setTable 5 (reg 12) (reg 13) (reg 27) (table 5 (reg 12) (reg 13) (reg 25))
def spliceIf := Cmd.ifLt (reg 27) (reg 14) spliceWrite .skip
def splice := Cmd.ifLt 0 (reg 25) (cmds [.set 26 (reg 25-1),seekSlot false,spliceIf]) .skip

theorem length_lt_cap {pts : Points} {σ : ℕ} (hw : BoundedWords (pointWords pts) σ) :
    pts.length+1< cap σ := by
  have ht := hw pts.length (by simp [pointWords])
  have hp : σ + 3 ≤ (σ + 3) ^ 8 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < σ + 3) (by decide : 1 ≤ 8))
  unfold cap;omega

theorem next_bound (pts : Points) (l b j : ℕ) (S : Set ℕ) :
    nextLive (catalog pts l b) S j ≤ pts.length := by
  rw [nextLive_eq_fst]
  cases eq : fst S ((catalog pts l b).drop (j+1)) with
  | zero => omega
  | succ a =>
    have ha := List.mem_of_mem_drop (fst_pos eq)
    unfold catalog at ha
    rw [List.mem_mergeSort] at ha
    have h := List.mem_of_mem_drop (List.mem_of_mem_take ha)
    simpa [xOrder] using h

theorem write_trace {R l b j p : ℕ} {s : NatState}
    (D : Set ℕ) (allow : addr 5 l b p ∈ D) (bg : 128< R) (lv : s.mem 12=l) (bk : s.mem 13=b)
    (sj : s.mem 25=j) (sp : s.mem 27=p) (hl : l< R) (hb : b< R) (hj : j< R) (hp : p< R)
    (v : s.mem (addr 5 l b j)< R) :
    TExec R D spliceWrite s 1 (s.put (addr 5 l b p) (s.mem (addr 5 l b j))) := by
  have ea : (address 5 (reg 12) (reg 13) (reg 27)).eval s.mem=addr 5 l b p := by
    change addr 5 (s.mem 12) (s.mem 13) (s.mem 27)=_;rw [lv,bk,sp]
  have eb : (address 5 (reg 12) (reg 13) (reg 25)).eval s.mem=addr 5 l b j := by
    change addr 5 (s.mem 12) (s.mem 13) (s.mem 25)=_;rw [lv,bk,sj]
  have ev : (table 5 (reg 12) (reg 13) (reg 25)).eval s.mem=s.mem (addr 5 l b j) := by
    unfold table;rw [Expr.eval,eb]
  rw [←ea,←ev]
  apply TExec.store
  · exact ⟨bg,by change 5< R;omega,⟨.inl (by decide),lv.trans_lt hl⟩,
      ⟨.inl (by decide),bk.trans_lt hb⟩,.inl (by decide),sp.trans_lt hp⟩
  · rw [ea];exact .inr (Nat.le_add_right _ _)
  · exact .inr (ea.symm ▸ allow)
  · refine ⟨⟨bg,by change 5< R;omega,⟨.inl (by decide),lv.trans_lt hl⟩,
      ⟨.inl (by decide),bk.trans_lt hb⟩,.inl (by decide),sj.trans_lt hj⟩,?_,?_⟩
    · rw [eb];exact .inr (Nat.le_add_right _ _)
    · rw [eb];exact v
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2000000

theorem splice_trace (pts : Points) (S : Set ℕ) (l b σ i : ℕ) (s : NatState)
    (D : Set ℕ) (grant : Allowed D pts S i) (hw : BoundedWords (pointWords pts) σ) (hl : l ≤ height pts.length)
    (hb : b * 2^l < pts.length) (h12 : s.mem 12 = l) (h13 : s.mem 13 = b)
    (h14 : s.mem 14 = (catalog pts l b).length) (hc : CatRepr s.mem pts S l b)
    (hs : (catalog pts l b)[s.mem 25]? = some i) (hi : i∈S) :
    DRun D (cap σ) splice s (22*l+19) (fun t =>
      ∃ pr, PredSpec (catalog pts l b) S (s.mem 25) pr ∧ Spliced l b (s.mem 25) pr s t) := by
  let ids := catalog pts l b
  have h := tree_of_catalog pts S l b σ s hw hl hb h12 h13 h14 hc
  have bg := h.big
  have jr : s.mem 25 < ids.length := (List.getElem?_eq_some_iff.mp hs).choose
  have nr : ids.length < cap σ := catalog_fits pts l b σ hw
  have ok : (0:Expr).small (cap σ) s.mem ∧ (reg 25).small (cap σ) s.mem :=
    ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩
  by_cases pos : 0< s.mem 25
  · obtain ⟨m,u,eu,mb,ret,ui,uo,uf⟩ := erase_call_trace pts S l b σ i s hw hl hb h12 h13 h14 hc hs pos
    have frame : ∀ a, a<26 ∨ 41< a → u.mem a=s.mem a := by
      intro a ha
      rw [uf a (by omega) (by omega)]
      exact Function.update_of_ne (by omega) _ _
    have ult : s.mem 25-1 < ids.length := by omega
    have hn : ids.length≤2^l := by
      simp only [ids,catalog,List.length_mergeSort,List.length_take]
      exact min_le_left _ _
    obtain ⟨hit,miss⟩ := seekBwd_correct (SlotLive ids S) ids.length l _ ult hn
    rw [callAns,if_pos ult] at ret
    change u.mem 27=(seekBwd (SlotLive ids S) ids.length l (s.mem 25-1)).getD ids.length at ret
    have u14 : u.mem 14=ids.length := (frame 14 (by decide)).trans h14
    have cmp : (0:Expr).eval s.mem < (reg 25).eval s.mem := pos
    have finish : ∀ n v, TExec (cap σ) D spliceIf u n v → n≤2 →
        ∃ k, TExec (cap σ) D splice s k v ∧ k≤22*l+19 := by
      intro n v ev nb
      have eud := texec_of_beval_storefree D eu (by simp [StoreFree,seekSlot,cmds,incr])
      cases eud with
      | seq e1 e2 =>
        exact ⟨_,.yes ok cmp (.seq e1 (.seq e2 (.seq ev (.skip _)))),by omega⟩
    cases hh : seekBwd (SlotLive ids S) ids.length l (s.mem 25-1) with
    | none =>
      rw [hh,Option.getD_none] at ret
      have et : TExec (cap σ) D spliceIf u 1 u :=
        .no (a:=reg 27) (b:=reg 14) ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
          (by change u.mem 14≤ u.mem 27;omega) (.skip _)
      obtain ⟨k,ek,kb⟩ := finish _ _ et (by decide)
      refine ⟨k,u,ek,kb,none,⟨by simp,?_⟩,ui,uo,?_⟩
      · intro _ q hq a ha live
        exact miss hh q (by omega) ⟨a,ha,live⟩
      · intro a ha;simpa using frame a ha
    | some p =>
      rw [hh,Option.getD_some] at ret
      obtain ⟨ple,pl,live,gap⟩ := hit _ hh
      have f5 : u.mem (addr 5 l b (s.mem 25)) = s.mem (addr 5 l b (s.mem 25)) :=
        frame _ (.inr (by unfold addr;omega))
      have small : u.mem (addr 5 l b (s.mem 25)) < cap σ := by
        rw [f5,(hc.1 _ _ hs).2.2 hi]
        exact (next_bound pts l b _ S).trans_lt (by have := length_lt_cap hw;omega)
      have allowed := (grant l hl b hb _ hs).2 p (by omega) live
        ((thread_target (catalog_nodup pts l b) hs hi).mpr ⟨by omega,fun q hq hq2 y hy hsy => gap q hq (by omega) ⟨y,hy,hsy⟩⟩)
      have write := write_trace D allowed bg ((frame 12 (by decide)).trans h12) ((frame 13 (by decide)).trans h13)
        (frame 25 (by decide)) ret h.tall (h13.symm.trans_lt h.block) (jr.trans nr) (pl.trans nr) small
      have et : TExec (cap σ) D spliceIf u 2 (u.put (addr 5 l b p) (u.mem (addr 5 l b (s.mem 25)))) :=
        .yes (a:=reg 27) (b:=reg 14) ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
          (by change u.mem 27< u.mem 14;omega) write
      obtain ⟨k,ek,kb⟩ := finish _ _ et (by decide)
      refine ⟨k,_,ek,kb,some p,⟨?_,by simp⟩,ui,uo,?_⟩
      · rintro r e
        obtain rfl := Option.some.inj e
        exact ⟨by omega,live,fun q q1 q2 a ha hs => gap q q1 (by omega) ⟨a,ha,hs⟩⟩
      · intro a ha
        simp [NatState.put,Function.update_apply,frame a ha,f5]
  · refine ⟨_,_,.no ok (le_of_not_gt pos) (.skip _),by omega,none,⟨by simp,?_⟩,rfl,rfl,?_⟩
    · intro _ q hq;omega
    · simp
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2200000

theorem anc_occupied {ids : List ℕ} {S : Set ℕ} {i j : ℕ} (nd : ids.Nodup)
    (hs : ids[j]?=some i) (k : ℕ) :
    ancBit ids S j k = occupied ids (S \ {i}) k (j/2^k) := by
  have iff1 := (ancBit_correct ids S i j nd hs k).trans (occupied_iff ids (S \ {i}) k (j/2^k)).symm
  have sm := anc_small ids S j k
  have sm' : occupied ids (S \ {i}) k (j/2^k) ≤ 1 := by unfold occupied;split <;> omega
  omega

theorem transport_cat {m m' : ℕ→ℕ} {pts : Points} {S : Set ℕ} {l b : ℕ}
    (h : CatRepr m pts S l b) (eq : ∀ a, 128≤ a → m' a=m a) : CatRepr m' pts S l b := by
  constructor
  · intro p i hi
    rw [eq _ (by unfold addr;omega),eq _ (by unfold addr;omega),eq _ (by unfold addr;omega)]
    exact h.1 p i hi
  · intro k hk r hr
    rw [eq _ (by unfold addr;omega)]
    exact h.2 k hk r hr

def SlotCost (D : Set ℕ) (C : ℕ) :=
  ∀ (pts : Points) (S : Set ℕ) (l b σ i : ℕ) (s : NatState),
    Allowed D pts S i → BoundedWords (pointWords pts) σ → l ≤ height pts.length → b * 2 ^ l < pts.length →
    s.mem 12 = l → s.mem 13 = b → s.mem 14 = (catalog pts l b).length →
    s.mem 4 = pts.length → i ∈ S → (catalog pts l b)[s.mem 25]? = some i →
    CatRepr s.mem pts S l b →
    ∃ m t, TExec (cap σ) D eraseSlot s m t ∧ m ≤ C * (l + 1) ∧
      t.input = s.input ∧ t.output = s.output ∧
      CatRepr t.mem pts (S \ {i}) l b ∧
      (∀ a, (∀ f ≥ 3, ∀ s', a ≠ addr f l b s') → (a < 25 ∨ 41 < a) → t.mem a = s.mem a)

theorem erased_trace (D : Set ℕ) : SlotCost D 35 := by
  intro pts S l b σ i s grant hw hl hb h12 h13 h14 h4 hi hs hc
  let ids := catalog pts l b
  let j := s.mem 25
  have tree := tree_of_catalog pts S l b σ s hw hl hb h12 h13 h14 hc
  have bg := tree.big
  have jp : j < ids.length := (List.getElem?_eq_some_iff.mp hs).choose
  have bound : j < cap σ := jp.trans (catalog_fits pts l b σ hw)
  obtain ⟨m,u,eu,mb,pr,pred,ui,uo,uf⟩ := splice_trace pts S l b σ i s D grant hw hl hb h12 h13 h14 hc hs hi
  have low (a : ℕ) (ha : a<26) : u.mem a=s.mem a := by
    rw [uf a (.inl ha),if_neg]
    rintro ⟨r,_,e⟩;unfold addr at e;omega
  have bit (k p : ℕ) : u.mem (addr 6 l b (Nat.pair k p))=s.mem (addr 6 l b (Nat.pair k p)) := by
    rw [uf _ (.inr (by unfold addr;omega)),if_neg]
    simp [addr,Nat.pair_eq_pair]
  let v := u.put 35 0
  let w := v.put 36 j
  let z := w.put 37 1
  let a := z.put 38 0
  have ev : TExec (cap σ) D (.set 35 0) u 1 v := .set (by change 0< cap σ;omega)
  have ew : TExec (cap σ) D (.set 36 (reg 25)) v 1 w := by
    have eq : v.mem 25=j := by simp [v,NatState.put,low 25 (by decide),j]
    unfold w;rw [←eq];exact .set ⟨.inl (by decide),by omega⟩
  have ez : TExec (cap σ) D (.set 37 1) w 1 z := .set (by change 1< cap σ;omega)
  have ea : TExec (cap σ) D (.set 38 0) z 1 a := .set (by change 0< cap σ;omega)
  have fa : Frame u a := (((Frame.put _ _ _ (by decide) (by decide)).trans (Frame.put _ _ _ (by decide) (by decide))).trans
    (Frame.put _ _ _ (by decide) (by decide))).trans (Frame.put _ _ _ (by decide) (by decide))
  have inv : AtLevel (cap σ) l b j 0 ids S a := by
    have tl := Nat.lt_two_pow_self (n:=l)
    have wide := tree.wide
    refine ⟨bg,by omega,wide,tree.bounded,jp,h13.symm.trans_lt tree.block,
      (fa.2.2 _ (by decide)).trans ((low 12 (by decide)).trans h12),
      (fa.2.2 _ (by decide)).trans ((low 13 (by decide)).trans h13),
      (fa.2.2 _ (by decide)).trans ((low 14 (by decide)).trans h14),?_,?_,?_,?_,?_⟩
    · simp [a,z,w,v,NatState.put]
    · simp [a,z,w,NatState.put]
    · simp [a,z,NatState.put]
    · simp [a,NatState.put,ancBit]
    · intro k _ kl inside
      rw [fa.2.2 _ (.inr (by unfold addr;omega)),bit]
      have eq := tree.bits k kl.le _ inside
      rw [h13] at eq
      exact eq
  obtain ⟨n,t,et,nb,ti,to',put,keep⟩ := loop_trace D (grant l hl b hb _ hs).1 (l+1) inv (by omega)
  refine ⟨_,_,.seq eu (.seq ev (.seq ew (.seq ez (.seq ea (.seq et (.skip _)))))),by omega,
    ti.trans ui,to'.trans uo,?_,?_⟩
  · apply transport_cat (catEraseBridge s.mem pts S l b j i pr hl hb hs hi pred.1 pred.2 hc)
    intro x hx
    by_cases hit : ∃ k, k≤ l ∧ x=addr 6 l b (Nat.pair k (j/2^k))
    · have no : ¬∃ p, pr=some p ∧ x=addr 5 l b p := by
        rintro ⟨p,_,eq⟩
        have bad := eq.symm.trans hit.choose_spec.2
        simp [addr,Nat.pair_eq_pair] at bad
      unfold erasePost
      rw [if_neg no,dif_pos hit,hs,Option.getD_some]
      exact (congrArg t.mem hit.choose_spec.2).trans
        ((put hit.choose (Nat.zero_le _) hit.choose_spec.1).trans (anc_occupied (catalog_nodup pts l b) hs _))
    · rw [keep x (.inr (by omega)) (fun k _ kl eq => hit ⟨k,kl,eq⟩),fa.2.2 x (.inr (by omega)),
        uf x (.inr (by omega))]
      unfold erasePost
      rw [dif_neg hit]
  · intro x outside far
    have ff : x<35 ∨ 41< x := by omega
    rw [keep x ff (fun r _ _ => outside 6 (by decide) _),fa.2.2 x ff,uf x (by omega),if_neg]
    rintro ⟨p,_,eq⟩;exact outside 5 (by decide) p eq
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2000000

theorem catalog_member (pts : Points) (l b i : ℕ) (hi : i< pts.length) :
    i∈catalog pts l b ↔ (xOrder pts).idxOf i / 2^l = b := by
  let xs := xOrder pts
  let r := xs.idxOf i
  let d := 2^l
  have dpos : 0< d := Nat.two_pow_pos _
  have mem : i∈xs := by simpa [xs,xOrder] using hi
  have nd : xs.Nodup := by unfold xs xOrder;rw [List.nodup_mergeSort];exact List.nodup_range
  have hr : r < xs.length := List.idxOf_lt_length_of_mem mem
  have atR : xs[r]=i := List.getElem_idxOf hr
  unfold catalog
  rw [List.mem_mergeSort,List.mem_iff_getElem?]
  change (∃ n, ((xs.drop (b*d)).take d)[n]?=some i) ↔ r/d=b
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨len,e⟩ := List.getElem?_eq_some_iff.mp hn
    simp only [List.length_take,List.length_drop] at len
    have hd : n< d := by omega
    have hu : b*d+n< xs.length := by omega
    have eq : xs[b*d+n]=i := by simpa only [List.getElem_take,List.getElem_drop] using e
    have eqr : b*d+n=r := (List.Nodup.getElem_inj_iff nd).mp (eq.trans atR.symm)
    rw [←eqr,Nat.add_comm,Nat.add_mul_div_right _ _ dpos,Nat.div_eq_of_lt hd,Nat.zero_add]
  · intro eq
    subst b
    have rem : r/d*d+r%d=r := by rw [Nat.mul_comm];exact Nat.div_add_mod _ _
    have small := Nat.mod_lt r dpos
    have len : r%d < ((xs.drop (r/d*d)).take d).length := by
      simp only [List.length_take,List.length_drop];omega
    refine ⟨r%d,List.getElem?_eq_some_iff.mpr ⟨len,?_⟩⟩
    rw [List.getElem_take,List.getElem_drop]
    exact (List.Nodup.getElem_inj_iff nd).mpr rem |>.trans atR

theorem fst_unaffected (S : Set ℕ) (i : ℕ) (xs : List ℕ) (out : i∉xs) :
    fst (S \ {i}) xs=fst S xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at out
    by_cases hx : x∈S
    · have h : x∈S \ {i} := ⟨hx,Ne.symm out.1⟩
      simp [fst,h,hx,Ne.symm out.1]
    · have h : x∉S \ {i} := fun e => hx e.1
      simpa [fst,h,hx] using ih out.2

theorem cat_unaffected {pts : Points} {S : Set ℕ} {l b i : ℕ} {m : ℕ→ℕ}
    (out : i∉catalog pts l b) (hc : CatRepr m pts S l b) :
    CatRepr m pts (S \ {i}) l b := by
  constructor
  · intro j x hx
    obtain ⟨e3,e4,e5⟩ := hc.1 j x hx
    refine ⟨e3,e4,fun live => ?_⟩
    rw [e5 live.1,nextLive_eq_fst,nextLive_eq_fst,fst_unaffected]
    exact fun h=>out (List.mem_of_mem_drop h)
  · intro k kl p hp
    rw [hc.2 k kl p hp]
    unfold occupied
    congr 1
    apply propext
    constructor
    · rintro ⟨x,hx,live⟩
      exact ⟨x,hx,live,fun eq => out (by rw [←show x=i from eq];exact List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
    · rintro ⟨x,hx,live⟩
      exact ⟨x,hx,live.1⟩

theorem len_catalog (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog,xOrder]

def Mixed (pts : Points) (S : Set ℕ) (i k : ℕ) (m : ℕ→ℕ) :=
  m 4=pts.length ∧
  (∀ a < pts.length, m (addr 0 0 0 a)=(point pts a).1 ∧ m (addr 1 0 0 a)=(point pts a).2.1) ∧
  (∀ r x, (xOrder pts)[r]?=some x → m (addr 2 0 0 x)=r) ∧
  ∀ l ≤ height pts.length, ∀ b, b*2^l< pts.length → CatRepr m pts (if l< k then S \ {i} else S) l b
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2000000
variable {pts : Points} {S : Set ℕ} {i k : ℕ} {m m' : ℕ→ℕ}

theorem Mixed.frame (h : Mixed pts S i k m) (reg : m' 4=m 4)
    (fr : ∀ a, 128≤ a → m' a=m a) : Mixed pts S i k m' := by
  refine ⟨reg.trans h.1,?_,?_,fun l hl b hb => transport_cat (h.2.2.2 l hl b hb) fr⟩
  · intro a ha
    rw [fr _ (by unfold addr;omega),fr _ (by unfold addr;omega)]
    exact h.2.1 a ha
  · intro r x hx
    rw [fr _ (by unfold addr;omega)]
    exact h.2.2.1 r x hx

theorem Mixed.update (h : Mixed pts S i k m) (hi : i< pts.length)
    (hc : CatRepr m' pts (S \ {i}) k ((xOrder pts).idxOf i/2^k))
    (fr : ∀ a, (∀ f ≥ 3, ∀ p, a≠addr f k ((xOrder pts).idxOf i/2^k) p) →
       (a < 25 ∨ 41 < a) → m' a=m a) :
    Mixed pts S i (k+1) m' := by
  have same : ∀ f l b p, f<3 ∨ l≠k ∨ b≠(xOrder pts).idxOf i/2^k →
      m' (addr f l b p)=m (addr f l b p) := by
    intro f l b p diff
    apply fr _ _ (.inr (by unfold addr;omega))
    intro g hg r eq
    simp [addr,Nat.pair_eq_pair] at eq;omega
  refine ⟨(fr 4 (by intros;unfold addr;omega) (by decide)).trans h.1,?_,?_,?_⟩
  · intro a ha
    rw [same 0 _ _ _ (.inl (by decide)),same 1 _ _ _ (.inl (by decide))]
    exact h.2.1 a ha
  · intro r x hx
    rw [same 2 _ _ _ (.inl (by decide))]
    exact h.2.2.1 r x hx
  · intro l hl b hb
    have old := h.2.2.2 l hl b hb
    by_cases eq : l=k ∧ b=(xOrder pts).idxOf i/2^k
    · obtain ⟨rfl,rfl⟩ := eq;rw [if_pos (by omega : l< l+1)];exact hc
    have diff : ∀ f p, m' (addr f l b p)=m (addr f l b p) :=
      fun f p=>same f l b p (by omega)
    have current : CatRepr m pts (if l< k+1 then S \ {i} else S) l b := by
      by_cases lk : l=k
      · subst l
        rw [if_neg (by omega : ¬k< k)] at old
        rw [if_pos (by omega : k< k+1)]
        exact cat_unaffected (fun mem=>eq ⟨rfl,((catalog_member pts k b i hi).mp mem).symm⟩) old
      · split_ifs at old ⊢ <;> first | exact old | omega
    constructor
    · intro r x hx
      rw [diff,diff,diff];exact current.1 r x hx
    · intro d hd r hr
      rw [diff];exact current.2 d hd r hr

theorem Mixed.done (h : Mixed pts S i (height pts.length+1) m) : Layout m pts (S \ {i}) := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro l hl b hb
  have cat := h.2.2.2 l hl b hb
  rw [if_pos (by omega : l< height pts.length+1)] at cat
  exact cat
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Cursor (pts : Points) (S : Set ℕ) (i k : ℕ) (s : NatState) : Prop where
  mixed : Mixed pts S i k s.mem
  id : s.mem 50=i
  rank : s.mem 51=(xOrder pts).idxOf i
  level : s.mem 12=k
  power : s.mem 8=2^k
  active : s.mem 21=1
  len : s.input=[]

def select := cmds [.set 13 (reg 51/reg 8),.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)),
  .set 25 (table 4 (reg 12) (reg 13) (reg 50)),eraseSlot]
def bump := Cmd.ifLt (reg 8) (reg 4) (cmds [.set 8 (2*reg 8),incr 12]) (.set 21 0)
def iterate := Cmd.whileLt 0 (reg 21) (cmds [.set 13 (reg 51/reg 8),
  .set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)),
  .set 25 (table 4 (reg 12) (reg 13) (reg 50)),eraseSlot,bump])

variable {pts : Points} {S : Set ℕ} {i k σ C : ℕ} {s : NatState}

theorem rank_lt (pts : Points) (i : ℕ) (hi : i< pts.length) :
    (xOrder pts).idxOf i< pts.length := by
  have mem : i∈xOrder pts := by simpa [xOrder] using hi
  simpa [xOrder] using List.idxOf_lt_length_of_mem mem

theorem select_trace (D : Set ℕ) (grant : Allowed D pts S i) (cost : SlotCost D C) (hw : BoundedWords (pointWords pts) σ)
    (hi : i< pts.length) (live : i∈S) (hk : k≤ height pts.length) (h : Cursor pts S i k s) :
    DRun D (cap σ) select s (3+C*(k+1)) (fun t => Mixed pts S i (k+1) t.mem ∧
      t.mem 50=i ∧ t.mem 51=(xOrder pts).idxOf i ∧ t.mem 12=k ∧ t.mem 8=2^k ∧ t.input=[] ∧ t.output=s.output ∧ t.mem 21=1) := by
  let r := (xOrder pts).idxOf i
  let b := r/2^k
  let ids := catalog pts k b
  have hr : r< pts.length := rank_lt pts i hi
  have hb : b*2^k< pts.length := lt_of_le_of_lt (Nat.div_mul_le_self _ _) hr
  have hc := h.mixed.2.2.2 k hk b hb
  rw [if_neg (by omega : ¬k< k)] at hc
  have mem : i∈ids := (catalog_member pts k b i hi).mpr rfl
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have slot : s.mem (addr 4 k b i)=j := (hc.1 _ _ hj).2.1
  have nj := (List.getElem?_eq_some_iff.mp hj).choose
  have fits : ids.length < cap σ := catalog_fits pts k b σ hw
  have pn := length_lt_cap hw
  have br : b≤ r := Nat.div_le_self _ _
  have rk : s.mem 51=r := h.rank
  have pw := h.power
  have sz := h.mixed.1
  let u := s.put 13 b
  let v := u.put 14 ids.length
  let w := v.put 25 j
  have w13 : w.mem 13=b := by simp [w,v,u,NatState.put]
  have w14 : w.mem 14=ids.length := by simp [w,v,NatState.put]
  have w12 : w.mem 12=k := by simp [w,v,u,NatState.put,h.level]
  have w4 : w.mem 4=pts.length := by simp [w,v,u,NatState.put,sz]
  have eq (a : ℕ) (ha : 128≤ a) : w.mem a=s.mem a := by
    simp [w,v,u,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
  have cw := transport_cat hc eq
  have tree := tree_of_catalog pts S k b σ w hw hk hb w12 w13 w14 cw
  have pr := tree.wide; have tl := tree.tall; have bg := tree.big
  have eu : TExec (cap σ) D (.set 13 (reg 51/reg 8)) s 1 u := by
    have e : (reg 51/reg 8 : Expr).eval s.mem=b := by
      change s.mem 51/s.mem 8=r/2^k;rw [rk,pw]
    unfold u;rw [←e];exact .set ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have ev : TExec (cap σ) D (.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8))) u 1 v := by
    have u8 : u.mem 8=2^k := by simp [u,NatState.put,pw]
    have u4 : u.mem 4=pts.length := by simp [u,NatState.put,sz]
    have u13 : u.mem 13=b := by simp [u,NatState.put]
    have e : (Expr.bin .min (reg 8) (reg 4-reg 13*reg 8)).eval u.mem=ids.length := by
      change min (u.mem 8) (u.mem 4-u.mem 13*u.mem 8)=(catalog pts k b).length
      rw [u8,u4,u13,len_catalog]
    unfold v;rw [←e]
    exact .set ⟨⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,
      ⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have ew : TExec (cap σ) D (.set 25 (table 4 (reg 12) (reg 13) (reg 50))) v 1 w := by
    have lv : v.mem 12=k := by simp [v,u,NatState.put,h.level]
    have bk : v.mem 13=b := by simp [v,u,NatState.put]
    have id : v.mem 50=i := by simp [v,u,NatState.put,h.id]
    have e : (address 4 (reg 12) (reg 13) (reg 50)).eval v.mem=addr 4 k b i := by
      change addr 4 (v.mem 12) (v.mem 13) (v.mem 50)=_;rw [lv,bk,id]
    have le : 128≤ addr 4 k b i := Nat.le_add_right _ _
    have get : (table 4 (reg 12) (reg 13) (reg 50)).eval v.mem=j := by
      unfold table;rw [Expr.eval,e]
      simp [v,u,NatState.put,Function.update_apply,show addr 4 k b i≠14 by omega,show addr 4 k b i≠13 by omega,slot]
    unfold w;rw [←get]
    apply TExec.set
    refine ⟨⟨bg,by change 4< cap σ;omega,⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,
      .inl (by decide),by omega⟩,?_,?_⟩
    · rw [e];exact .inr le
    · exact get.trans_lt (nj.trans fits)
  have wj : ids[w.mem 25]?=some i := by simpa [w,NatState.put] using hj
  obtain ⟨m,t,et,mb,ti,to',post,frame⟩ := cost pts S k b σ i w grant hw hk hb w12 w13 w14 w4 live wj cw
  have wm := h.mixed.frame (m':=w.mem) (w4.trans sz.symm) eq
  have norm : Mixed pts S i (k+1) t.mem := wm.update hi post frame
  have same (a : ℕ) (small : a<128) (far : a<25 ∨ 41< a) : t.mem a=w.mem a :=
    frame a (by intros;unfold addr;omega) far
  refine ⟨_,_,.seq eu (.seq ev (.seq ew (.seq et (.skip _)))),by omega,norm,?_,?_,?_,?_,ti.trans h.len,to',?_⟩
  · rw [same _ (by decide) (by decide)];simp [w,v,u,NatState.put,h.id]
  · rw [same _ (by decide) (by decide)];simp [w,v,u,NatState.put,h.rank]
  · rw [same _ (by decide) (by decide),w12]
  · rw [same _ (by decide) (by decide)];simp [w,v,u,NatState.put,h.power]
  · rw [same _ (by decide) (by decide)];simp [w,v,u,NatState.put,h.active]
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {pts : Points} {S : Set ℕ} {i k σ C : ℕ} {s : NatState}
theorem more_levels (n k : ℕ) (hn : 0< n) : 2^k < n ↔ k < height n := by
  unfold height
  rw [max_eq_right hn]
  constructor
  · intro lt
    by_contra! ge
    have h := (Nat.le_pow_clog (by decide : 1<2) n).trans (Nat.pow_le_pow_right (by decide : 0<2) ge)
    omega
  · intro lt
    by_contra! ge
    exact (not_le.mpr lt) (Nat.clog_le_of_le_pow ge)

theorem iteration_trace (D : Set ℕ) (grant : Allowed D pts S i) (cost : SlotCost D C) (hw : BoundedWords (pointWords pts) σ)
    (hi : i< pts.length) (live : i∈S) (fuel : ℕ)
    (hk : k≤ height pts.length) (hf : k+fuel=height pts.length) (h : Cursor pts S i k s) :
    DRun D (cap σ) iterate s ((8+C*H pts.length)*(fuel+1)+1)
      (fun t => Layout t.mem pts (S \ {i}) ∧ t.input=[] ∧ t.output=s.output) := by
  induction fuel generalizing k s with
  | zero =>
    have keq : k=height pts.length := by omega
    obtain ⟨m,u,eu,mb,hm,uid,ur,ul,up,ui,uo,uactive⟩ := select_trace D grant cost hw hi live hk h
    have un := hm.1
    have small := length_lt_cap hw
    have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
    have pw : 2^k < cap σ := by
      have hb : 0*2^k< pts.length := by simp;omega
      have hc := h.mixed.2.2.2 k hk 0 hb
      rw [if_neg (by omega : ¬ k< k)] at hc
      let v := ((s.put 13 0).put 14 (catalog pts k 0).length)
      have cv : CatRepr v.mem pts S k 0 := by
        apply transport_cat hc
        intro a ha
        simp [v,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
      exact (tree_of_catalog pts S k 0 σ v hw hk hb (by simp [v,NatState.put,h.level])
        (by simp [v,NatState.put]) (by simp [v,NatState.put]) cv).wide
    have stop : u.mem 4≤ u.mem 8 := by
      have := (more_levels pts.length k (by omega)).not.mpr (by omega);omega
    let v := u.put 21 0
    have ev : TExec (cap σ) D bump u 2 v :=
      .no (a:=reg 8) (b:=reg 4) ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩ (by change u.mem 4≤ u.mem 8;exact stop) (.set (by change 0< cap σ;omega))
    have v21 : v.mem 21=0 := by simp [v,NatState.put]
    have end' : TExec (cap σ) D iterate v 1 v :=
      .stop ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩ (by change v.mem 21≤0;omega)
    have vm : Mixed pts S i (height pts.length+1) v.mem := by
      rw [←keq]
      exact hm.frame (by simp [v,NatState.put]) (fun a ha => Function.update_of_ne (by omega) _ _)
    have one := h.active
    unfold select cmds at eu
    cases eu with
    | seq e1 e =>
      cases e with
      | seq e2 e =>
        cases e with
        | seq e3 e =>
          cases e with
          | seq e4 e =>
            cases e
            refine ⟨_,_,.more ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩
              (by change 0< s.mem 21;omega) (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq ev (.skip _)))))) end',
              ?_,vm.done,ui,uo⟩
            unfold H;rw [keq] at mb;omega
  | succ fuel ih =>
    obtain ⟨m,u,eu,mb,hm,uid,ur,ul,up,ui,uo,uactive⟩ := select_trace D grant cost hw hi live hk h
    have un := hm.1
    have small := length_lt_cap hw
    have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
    have more := (more_levels pts.length k (by omega)).mpr (by omega)
    have tl := Nat.lt_two_pow_self (n:=k)
    let v := u.put 8 (2^(k+1))
    let z := v.put 12 (k+1)
    have ev : TExec (cap σ) D (.set 8 (2*reg 8)) u 1 v := by
      have eq : (2*reg 8 : Expr).eval u.mem = 2^(k+1) := by
        change 2*u.mem 8=_;rw [up,pow_succ']
      unfold v;rw [←eq]
      exact .set ⟨by change 2< cap σ;omega,.inl (by decide),by omega⟩
    have ez : TExec (cap σ) D (incr 12) v 1 z := by
      have lv : v.mem 12=k := by simp [v,NatState.put,ul]
      have eq : (reg 12+1 : Expr).eval v.mem=k+1 := by change v.mem 12+1=_;omega
      unfold z;rw [←eq]
      exact .set ⟨⟨.inl (by decide),by omega⟩,by change 1< cap σ;omega⟩
    have bump' : TExec (cap σ) D bump u 3 z :=
      .yes (a:=reg 8) (b:=reg 4) ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
        (by change u.mem 8< u.mem 4;omega) (.seq ev (.seq ez (.skip _)))
    have zm : Mixed pts S i (k+1) z.mem := by
      apply hm.frame (by simp [z,v,NatState.put])
      intro a ha
      simp [z,v,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
    have one := h.active
    have ua : u.mem 21=1 := by
      exact uactive
    have hz : Cursor pts S i (k+1) z := by
      refine ⟨zm,?_,?_,?_,?_,?_,ui⟩
      all_goals simp [z,v,NatState.put,uid,ur,ua]
    obtain ⟨n,t,et,nb,lay,ti,to'⟩ := ih (by omega) (by omega) hz
    have le := Nat.mul_le_mul_left C (show k+1≤ H pts.length by unfold H;omega)
    unfold select cmds at eu
    cases eu with
    | seq e1 e =>
      cases e with
      | seq e2 e =>
        cases e with
        | seq e3 e =>
          cases e with
          | seq e4 e =>
            cases e
            refine ⟨_,_,.more ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩
              (by change 0< s.mem 21;omega) (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq bump' (.skip _)))))) et,
              ?_,lay,ti,to'.trans uo⟩
            rw [Nat.mul_succ];omega
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical Seek
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

theorem erase_cmd_trace (D : Set ℕ) (pts : Points) (S : Set ℕ) (i σ : ℕ) (s : NatState)
    (grant : Allowed D pts S i) (sub : S ⊆ {j | j< pts.length}) (live : i ∈ S)
    (hw : BoundedWords (pointWords pts) σ) (input : s.input=[i]) (lay : Layout s.mem pts S) :
    ∃ n t, TExec (cap σ) D eraseCmd s n t ∧ n ≤ 49*(H pts.length)^2 ∧ t.input=[] ∧
      t.output=s.output ∧ Layout t.mem pts (S \ {i}) := by
  have hi : i< pts.length := sub live
  have small := length_lt_cap hw
  have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
  let r := (xOrder pts).idxOf i
  have hr : r< pts.length := rank_lt pts i hi
  have lt : r<(xOrder pts).length := by simpa [xOrder] using hr
  have hx : (xOrder pts)[r]?=some i := List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
  have rank : s.mem (addr 2 0 0 i)=r := lay.2.2.1 _ _ hx
  let u := {(s.put 50 i) with input:=[]}
  let v := u.put 51 r
  let x := v.put 12 0
  let y := x.put 8 1
  let z := y.put 21 1
  have eu : TExec (cap σ) D (.read 50) s 1 u := .read input (by omega)
  have ev : TExec (cap σ) D (.set 51 (table 2 0 0 (reg 50))) u 1 v := by
    have id : u.mem 50=i := by simp [u,NatState.put]
    have ea : (address 2 0 0 (reg 50)).eval u.mem=addr 2 0 0 i := by
      change addr 2 0 0 (u.mem 50)=_;rw [id]
    have le : 128≤ addr 2 0 0 i := Nat.le_add_right _ _
    have get : (table 2 0 0 (reg 50)).eval u.mem=r := by
      unfold table;rw [Expr.eval,ea]
      simp [u,NatState.put,Function.update_apply,show addr 2 0 0 i≠50 by omega,rank]
    unfold v;rw [←get]
    apply TExec.set
    refine ⟨⟨bg,by change 2< cap σ;omega,by change 0< cap σ;omega,by change 0< cap σ;omega,
      .inl (by decide),by omega⟩,?_,?_⟩
    · rw [ea];exact .inr le
    · exact get.trans_lt (by omega)
  have ex : TExec (cap σ) D (.set 12 0) v 1 x := .set (by change 0< cap σ;omega)
  have ey : TExec (cap σ) D (.set 8 1) x 1 y := .set (by change 1< cap σ;omega)
  have ez : TExec (cap σ) D (.set 21 1) y 1 z := .set (by change 1< cap σ;omega)
  have base : Mixed pts S i 0 s.mem := by
    refine ⟨lay.1,lay.2.1,lay.2.2.1,?_⟩
    intro k hk b hb;rw [if_neg (Nat.not_lt_zero _)];exact lay.2.2.2 _ hk _ hb
  have inv : Cursor pts S i 0 z := by
    refine ⟨base.frame ?_ ?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [z,y,x,v,u,NatState.put]
    · intro a ha
      simp [z,y,x,v,u,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
    all_goals simp [z,y,x,v,u,r,NatState.put]
  obtain ⟨n,t,et,bnd,layout,ti,to'⟩ := iteration_trace D grant (erased_trace D) hw hi live (height pts.length)
    (Nat.zero_le _) (Nat.zero_add _) inv
  refine ⟨_,_,.seq eu (.seq ev (.seq ex (.seq ey (.seq ez (.seq et (.skip _)))))),?_,ti,to',layout⟩
  change n ≤ (8 + 35 * H pts.length)*H pts.length+1 at bnd
  have pos : 1≤ H pts.length := Nat.le_add_left _ _
  have sq : H pts.length≤ H pts.length^2 := by nlinarith
  nlinarith

end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynBrooks
open DynApproxIdx.Main.RangeTree
open LiveCalls

def writable {w : ℕ} (pts : Points) (i : ℕ) (c : Config w) : Set ℕ :=
  {a | DeletionCells pts i a ∧ c.mem a ≠ 0}

theorem allowed_original {w : ℕ} {pts : Points} {S : Set ℕ} {i : ℕ} {c : Config w}
    (hi : i< pts.length) (live : i∈S) (rep : Represents c pts S) :
    Allowed (writable pts i c) pts S i := by
  intro l hl b hb j hj
  have mem := List.mem_iff_getElem?.mpr ⟨j,hj⟩
  have eq := (catalog_member pts l b i hi).mp mem
  have len := (List.getElem?_eq_some_iff.mp hj).choose
  have cat := rep.2.2.2 l hl b hb
  constructor
  · intro r hr
    have low := Nat.div_mul_le_self j (2^r)
    have high : j < (j/2^r+1)*2^r := by
      have pos := Nat.two_pow_pos r
      exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    constructor
    · refine ⟨l,hl,?_⟩
      dsimp only
      rw [eq]
      exact .inr ⟨r,hr,_,low.trans_lt len,rfl⟩
    · have one := (occupied_iff (catalog pts l b) S r (j/2^r)).mpr
        ⟨j,low,high,len,i,hj,live⟩
      have val := (cat.2 r hr _ (low.trans_lt len)).trans one
      intro zero
      rw [zero] at val
      simp at val
  · intro p pj hp hn
    constructor
    · refine ⟨l,hl,?_⟩
      dsimp only
      rw [eq]
      exact .inl ⟨p,pj.trans len,rfl⟩
    · obtain ⟨x,px,lx⟩ := hp
      have val := ((cat.1 p x px).2.2 lx).trans hn
      intro zero
      rw [zero] at val
      simp at val

def addInput (s : NatState) (tail : List ℕ) : NatState := {s with input := s.input++tail}
theorem append_input {R : ℕ} {D : Set ℕ} {cmd : Cmd} {s t : NatState} {n : ℕ}
    (h : TExec R D cmd s n t) (tail : List ℕ) :
    TExec R D cmd (addInput s tail) n (addInput t tail) := by
  induction h with
  | skip => exact .skip _
  | set ok => exact .set ok
  | store ok ext safe bound => exact .store ok ext safe bound
  | read hx bound => exact .read (by simp [addInput,hx]) bound
  | write ok => exact .write ok
  | seq _ _ il ir => exact .seq il ir
  | yes ok test _ ih => exact .yes ok test ih
  | no ok test _ ih => exact .no ok test ih
  | stop ok test => exact .stop ok test
  | more ok test _ _ ib ir => exact .more ok test ib ir

theorem used_bound {w : ℕ} (c d : Config w)
    (z : ∀ a, 128≤ a → c.mem a=0 → d.mem a=0) : usedCells d ≤ usedCells c+128 := by
  have sub : {a | d.mem a≠0} ⊆ {a | c.mem a≠0} ∪ (Finset.range 128 : Set ℕ) := by
    intro a ha
    by_cases h : a<128
    · exact .inr (Finset.mem_range.mpr h)
    · exact .inl (fun eq => ha (z a (by omega) eq))
  exact (Set.encard_le_encard sub).trans (by
    simpa only [usedCells,Set.encard_coe_eq_coe_finsetCard,Finset.card_range,Nat.cast_ofNat] using Set.encard_union_le ({a | c.mem a≠0} : Set ℕ) (Finset.range 128 : Set ℕ))

theorem agree_represents {w : ℕ} {pts : Points} {S : Set ℕ} {c : Config w} {t : NatState}
    (mt : Matches t (view c)) (lay : Layout t.mem pts S) : Represents c pts S := by
  have eq (a : ℕ) (ha : 128≤ a) : (c.mem a).toNat=t.mem a := mt.mem a (.inr ha)
  refine ⟨(mt.mem 4 (.inl (by decide))).trans lay.1,?_,?_,?_⟩
  · intro i hi
    rw [eq _ (by unfold addr;omega),eq _ (by unfold addr;omega)]
    exact lay.2.1 i hi
  · intro r i hr
    rw [eq _ (by unfold addr;omega)];exact lay.2.2.1 r i hr
  · intro l hl b hb
    have cat := lay.2.2.2 l hl b hb
    constructor
    · intro r i hr
      rw [eq _ (by unfold addr;omega),eq _ (by unfold addr;omega),eq _ (by unfold addr;omega)]
      exact cat.1 r i hr
    · intro k hk r hr
      rw [eq _ (by unfold addr;omega)]
      exact cat.2 k hk r hr
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
open DynBrooks
open DynApproxIdx.Main.RangeTree
open LiveCalls
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem erase_room : eraseCmd.room := by
  simp only [eraseCmd,eraseSlot,seekSlot,cmds,incr,Cmd.room,setTable]
  repeat' first | apply And.intro | decide
  all_goals first | exact True.intro | exact (by decide : 50<64)

theorem physical_erase (link : TracedLinkSpec) : LiveCalls.EraseSpec := by
  refine ⟨8*(eraseCmd.degree+1),(eraseCmd.emit.size+2)*49,by positivity,by positivity,?_⟩
  intro pts S i σ w pc P η c tail sub live rep call entry code input
  let s : NatState := ⟨fun j => (c.mem j).toNat,[i],c.output⟩
  have lay : Layout s.mem pts S := rep
  let D := writable pts i c
  have grant : Allowed D pts S i := allowed_original (sub live) live rep
  obtain ⟨n,t,ex,bnd,ti,to',lyt⟩ := erase_cmd_trace D pts S i σ s grant sub live call.1 rfl lay
  have start : Matches (addInput s tail) (view c) := ⟨fun _ _ => rfl,input,rfl⟩
  obtain ⟨k,stepBound,exit',mt,inside,frame⟩ := link eraseCmd erase_room σ w call.2.2 D
    _ _ n (append_input ex tail) P η pc c entry code start
  have zeros : ∀ j≤ k, ∀ a, 128≤ a → c.mem a=0 → (run P η c j).mem a=0 := by
    intro j hj a ha z
    exact ((frame j hj).2 a ha (fun e => e.2 z)).trans z
  refine ⟨k,?_,⟨exit',inside,fun j hj => (frame j hj).1⟩,?_,mt.output.trans to',agree_represents mt lyt,?_,zeros,
    fun j hj => used_bound c _ (zeros j hj)⟩
  · exact stepBound.trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ bnd)
  · change (view (run P η c k)).input=tail
    rw [mt.input];simp [addInput,ti]
  · intro j hj a ha outside
    exact (frame j hj).2 a ha (fun e => outside e.1)

end DynApproxIdx.Main.RangeTree.RAM.Delete
namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op
open DynBrooks
variable {w : ℕ}
def PrimSafe (D : Set ℕ) : Prim → State w → Prop
  | .one d, _ | .copy d _, _ | .add d _ _, _ | .sub d _ _, _ | .mul d _ _, _
  | .div d _ _, _ | .mod d _ _, _ | .shift d _ _, _ | .load d _, _ | .read d, _ => d < 128
  | .store p _, s => (s.mem p).toNat < 128 ∨ (s.mem p).toNat ∈ D
  | .write _, _ => True
inductive SExec (w : ℕ) (k : Set ℕ) : Block → State w → ℕ → State w → Prop where
  | skip (s : State w) : SExec w k Block.skip s 0 s
  | prim {op : Prim} {s t : State w} (safe : PrimSafe k op s) (ok : op.eval s = some t) :
      SExec w k (Block.prim op) s 1 t
  | seq {x y : Block} {s u t : State w} {m n : ℕ}
      (left : SExec w k x s m u) (right : SExec w k y u n t) :
      SExec w k (Block.seq x y) s (m + n) t
  | yes {r : ℕ} {x y : Block} {s t : State w} {n : ℕ} (test : (s.mem r).msb = true)
      (next : SExec w k x s n t) : SExec w k (Block.branch r x y) s (1 + n) t
  | no {r : ℕ} {x y : Block} {s t : State w} {n : ℕ} (test : (s.mem r).msb = false)
      (next : SExec w k y s n t) : SExec w k (Block.branch r x y) s (1 + n + 1) t
  | stop {r : ℕ} {x : Block} {s : State w} (test : (s.mem r).msb = false) :
      SExec w k (Block.loop r x) s 2 s
  | more {r : ℕ} {x : Block} {s u t : State w} {m n : ℕ} (test : (s.mem r).msb = true)
      (body : SExec w k x s m u) (rest : SExec w k (Block.loop r x) u n t) :
      SExec w k (Block.loop r x) s (1 + m + 1 + n) t
end DynApproxIdx.Main.IndexEntry.QueryRecovery
namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op
open DynBrooks
variable {w : ℕ}
def LinkFrame (k : Set ℕ) (c d : Config w) :=
  d.coinPos=c.coinPos ∧ ∀ a, 128≤ a → a ∉ k → d.mem a=c.mem a
theorem frame_refl (k : Set ℕ) (c : Config w) : LinkFrame k c c :=
  ⟨rfl,fun _ _ _ => rfl⟩
theorem frame_trans {k : Set ℕ} {a b c : Config w} (h : LinkFrame k a b) (g : LinkFrame k b c) :
    LinkFrame k a c := ⟨g.1.trans h.1,fun x hx hs => (g.2 x hx hs).trans (h.2 x hx hs)⟩
theorem run_add' (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c m) n := by
  unfold run;rw [Nat.add_comm,Function.iterate_add_apply]

theorem run_succ_right (P : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω c (t + 1) = step P ω (run P ω c t) := by
  simp only [run]; exact Function.iterate_succ_apply' _ _ _

theorem run_one_then (P : Program) (ω : ℕ → BitVec w) (c : Config w) (n : ℕ) :
    run P ω c (1 + n) = run P ω (step P ω c) n := by
  rw [show 1 + n = n + 1 from Nat.add_comm 1 n]
  rfl

theorem step_bltz_true (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = true) :
    step P ω c = { c with pc := l } := by
  simp [step, h, hm]

theorem step_bltz_false (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = false) :
    step P ω c = { c with pc := c.pc + 1 } := by
  simp [step, h, hm]

theorem step_jmp (P : Program) (ω : ℕ → BitVec w) (c : Config w) {l : ℕ}
    (h : P[c.pc]? = some (Instr.jmp l)) : step P ω c = { c with pc := l } := by
  simp [step, h]

theorem frame_pc {k : Set ℕ} (c : Config w) (l : ℕ) :
    LinkFrame k c { c with pc := l } :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem code_length : ∀ (b : Block) (pc : ℕ), (b.code pc).length = b.size := by
  intro b
  induction b with
  | skip => intro pc; rfl
  | prim op => intro pc; rfl
  | seq x y ihx ihy =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, ihx, ihy]
  | branch r x y ihx ihy =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil,
      ihx, ihy]
    try omega
  | loop r body ih =>
    intro pc
    simp only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil, ih]
    try omega

theorem rat_left {P : Program} {pc : ℕ} {A B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (A ++ B)) :
    DynApproxIdx.Main.RangeTree.RAM.At P pc A := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rw [this]
  exact List.getElem?_append_left hi

theorem rat_right {P : Program} {pc : ℕ} {A B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (A ++ B)) :
    DynApproxIdx.Main.RangeTree.RAM.At P (pc + A.length) B := by
  intro i hi
  have := h (A.length + i) (by rw [List.length_append]; omega)
  rw [show pc + A.length + i = pc + (A.length + i) by omega, this]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem rat_head {P : Program} {pc : ℕ} {ins : Instr} {B : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (ins :: B)) : P[pc]? = some ins := by
  have := h 0 (by simp)
  simpa using this

theorem rat_tail {P : Program} {pc : ℕ} {ins : Instr} {L : Program}
    (h : DynApproxIdx.Main.RangeTree.RAM.At P pc (ins :: L)) :
    DynApproxIdx.Main.RangeTree.RAM.At P (pc + 1) L := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  rw [show pc + 1 + i = pc + (i + 1) by omega, this]
  simp
theorem sexec_run {k : Set ℕ} {b : Block} {s : State w} {n : ℕ} {t : State w}
    (h : SExec w k b s n t) :
    ∀ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (pc : ℕ),
      DynApproxIdx.Main.RangeTree.RAM.At P pc (b.code pc) → c.pc = pc → view c = s →
      (run P ω c n).pc = pc + b.size ∧ view (run P ω c n) = t ∧
      (run P ω c n).coinPos = c.coinPos ∧
      ∀ j ≤ n, LinkFrame k c (run P ω c j) ∧
        (j < n → ∀ i, P[(run P ω c j).pc]? ≠ some (Instr.coin i)) := by
  induction h with
  | skip s =>
    intro P ω c pc hAt hpc hv
    refine ⟨by simpa [run, Block.size] using hpc, by simpa [run] using hv, rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨frame_refl k c, fun h => absurd h (by omega)⟩
  | @prim op s t hsafe hok =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.prim op).code pc = [op.instr] := rfl
    rw [hcode] at hAt
    have hget : P[c.pc]? = some op.instr := by rw [hpc]; exact rat_head hAt

    have hr : run P ω c 1 = step P ω c := rfl
    have hnr : ∀ i, P[c.pc]? ≠ some (Instr.coin i) := by
      intro i;rw [hget];cases op <;> simp [Prim.instr]
    have hp : (step P ω c).pc=c.pc+1 ∧ view (step P ω c)=t ∧ LinkFrame k c (step P ω c) := by
      cases op <;> simp only [PrimSafe,view] at hsafe
      all_goals first | (rename_i d; cases hh : c.input <;> simp [Prim.eval,view,hh] at hok; done) | skip
      all_goals first | (simp only [Prim.eval,view,Option.some.injEq] at hok; subst t) | skip
      all_goals try
        simp [step,hget,Prim.instr,view,put,Config.assign,LinkFrame]
        intro a ha hs
        apply Function.update_of_ne
        intro eq;subst a;first | omega | exact hs (hsafe.resolve_left (by omega))
      all_goals try solve | simp [step,hget,Prim.instr,view,put,Config.assign,LinkFrame]
      all_goals
        cases hh : c.input <;> simp [Prim.eval,view,hh] at hok
        subst t
        simp [step,hget,Prim.instr,view,put,Config.assign,LinkFrame,hh]
        intro a ha hs
        exact Function.update_of_ne (by omega) _ _
    refine ⟨by rw [hr,hp.1,hpc];rfl,hp.2.1,hp.2.2.1,?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j 1 with hj0 | hj1
      · have : j = 0 := by omega
        subst this
        exact ⟨frame_refl k c, fun _ => hnr⟩
      · have : j = 1 := by omega
        subst this
        exact ⟨hp.2.2,fun h => absurd h (by omega)⟩
  | @seq x y s u t m n left right ihl ihr =>
    intro P ω c pc hAt hpc hv
    have hcode : (Block.seq x y).code pc = x.code pc ++ y.code (pc + x.size) := rfl
    rw [hcode] at hAt
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P pc (x.code pc) := rat_left hAt
    have hAty : DynApproxIdx.Main.RangeTree.RAM.At P (pc + x.size) (y.code (pc + x.size)) := by
      have := rat_right hAt
      rwa [code_length] at this
    obtain ⟨p1, v1, c1, f1⟩ := ihl P ω c pc hAtx hpc hv
    obtain ⟨p2, v2, c2, f2⟩ := ihr P ω (run P ω c m) (pc + x.size) hAty p1 v1
    rw [run_add' P ω c m n]
    refine ⟨?_, v2, by rw [c2, c1], ?_⟩
    · rw [p2]; simp only [Block.size]; omega
    · intro j hj
      by_cases hjm : j < m
      · obtain ⟨hf, hnr⟩ := f1 j hjm.le
        exact ⟨hf, fun _ => hnr hjm⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = m + j' := ⟨j - m, by omega⟩
        obtain ⟨hf2, hnr2⟩ := f2 j' (by omega)
        rw [run_add' P ω c m j']
        exact ⟨frame_trans (f1 m le_rfl).1 hf2, fun hlt => hnr2 (by omega)⟩
  | @yes r x y s t n test next ih =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.branch r x y).code pc =
        [Instr.bltz r (pc+2+y.size)] ++ (y.code (pc+1) ++
          ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size))) := by simp only [Block.code,List.append_assoc]
    rw [hcode] at hAt
    have hAtc : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2+y.size) ::
        (y.code (pc+1) ++ ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size)))) := hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2+y.size)) := by
      rw [hpc]; exact rat_head hAtc
    have h1 := rat_right hAt
    have h2 := rat_right h1
    have h3 := rat_right h2
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P (pc+2+y.size) (x.code (pc+2+y.size)) := by
      have e : pc + [Instr.bltz r (pc+2+y.size)].length + (y.code (pc+1)).length +
          [Instr.jmp (pc+(2+x.size+y.size))].length = pc + 2 + y.size := by
        simp only [List.length_singleton, code_length]; omega
      rwa [e] at h3
    have hstep : step P ω c = { c with pc := pc+2+y.size } :=
      step_bltz_true P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.coin i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ih P ω { c with pc := pc+2+y.size } (pc+2+y.size) hAtx rfl rfl
    rw [run_one_then, hstep]
    refine ⟨?_, v1, c1, ?_⟩
    · rw [p1]; simp only [Block.size]; omega
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        exact ⟨frame_refl k c, fun _ => hnr0⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
        obtain ⟨hf, hnr⟩ := f1 j' (by omega)
        rw [run_one_then, hstep]
        exact ⟨frame_trans (frame_pc c _) hf, fun hlt => hnr (by omega)⟩
  | @no r x y s t n test next ih =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.branch r x y).code pc =
        [Instr.bltz r (pc+2+y.size)] ++ (y.code (pc+1) ++
          ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size))) := by simp only [Block.code,List.append_assoc]
    rw [hcode] at hAt
    have hAtc : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2+y.size) ::
        (y.code (pc+1) ++ ([Instr.jmp (pc+(2+x.size+y.size))] ++ x.code (pc+2+y.size)))) := hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2+y.size)) := by
      rw [hpc]; exact rat_head hAtc
    have h1 := rat_right hAt
    have hAty : DynApproxIdx.Main.RangeTree.RAM.At P (pc+1) (y.code (pc+1)) := by
      have := rat_left h1
      simpa using this
    have h2 := rat_right h1
    have hjmp : P[pc + 1 + y.size]? = some (Instr.jmp (pc+(2+x.size+y.size))) := by
      have := rat_head h2
      simpa [code_length] using this
    have hstep : step P ω c = { c with pc := c.pc + 1 } := step_bltz_false P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.coin i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ih P ω { c with pc := c.pc + 1 } (pc+1) hAty
      (by show c.pc + 1 = pc + 1; rw [hpc]) rfl
    have hjpc : P[(run P ω { c with pc := c.pc + 1 } n).pc]? =
        some (Instr.jmp (pc+(2+x.size+y.size))) := by
      rw [p1]; exact hjmp
    have hjstep : step P ω (run P ω { c with pc := c.pc + 1 } n) =
        { run P ω { c with pc := c.pc + 1 } n with pc := pc+(2+x.size+y.size) } :=
      step_jmp P ω _ hjpc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_succ_right, run_one_then, hstep, hjstep]; rfl
    · rw [run_succ_right, run_one_then, hstep, hjstep]; exact v1
    · rw [run_succ_right, run_one_then, hstep, hjstep]; exact c1
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        exact ⟨frame_refl k c, fun _ => hnr0⟩
      · by_cases hjn : j ≤ 1 + n
        · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
          obtain ⟨hf, hnr⟩ := f1 j' (by omega)
          rw [run_one_then, hstep]
          refine ⟨frame_trans (frame_pc c _) hf, fun _ => ?_⟩
          by_cases hjj : j' < n
          · exact hnr hjj
          · have hjn' : j' = n := by omega
            rw [hjn']
            intro i hi
            rw [hjpc] at hi
            cases hi
        · have hj' : j = 1 + n + 1 := by omega
          subst hj'
          rw [run_succ_right, run_one_then, hstep, hjstep]
          exact ⟨frame_trans (frame_trans (frame_pc c _) (f1 n le_rfl).1) (frame_pc _ _),
            fun hlt => absurd hlt (by omega)⟩
  | @stop r x s test =>
    intro P ω c pc hAt hpc hv
    subst hv
    have hcode : (Block.loop r x).code pc =
        Instr.bltz r (pc+2) :: Instr.jmp (pc+(3+x.size)) ::
          (x.code (pc+2) ++ [Instr.jmp pc]) := rfl
    rw [hcode] at hAt
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by
      rw [hpc]; exact rat_head hAt
    have hjmp : P[pc+1]? = some (Instr.jmp (pc+(3+x.size))) := by
      have := rat_head (rat_tail hAt)
      simpa using this
    have hstep : step P ω c = { c with pc := c.pc + 1 } := step_bltz_false P ω c hget test
    have hjpc : P[(step P ω c).pc]? = some (Instr.jmp (pc+(3+x.size))) := by
      rw [hstep]
      show P[c.pc + 1]? = _
      rw [hpc]; exact hjmp
    have hstep2 : step P ω (step P ω c) = { step P ω c with pc := pc+(3+x.size) } :=
      step_jmp P ω _ hjpc
    have hr : run P ω c 2 = step P ω (step P ω c) := rfl
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.coin i) := by
      intro i hi; rw [hget] at hi; cases hi
    have hnr1 : ∀ i, P[(step P ω c).pc]? ≠ some (Instr.coin i) := by
      intro i hi; rw [hjpc] at hi; cases hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hstep2]; rfl
    · rw [hr, hstep2, hstep]; rfl
    · rw [hr, hstep2, hstep]
    · intro j hj
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact ⟨frame_refl k c, fun _ => hnr0⟩
      · refine ⟨?_, fun _ => hnr1⟩
        show LinkFrame k c (step P ω c)
        rw [hstep]; exact frame_pc c _
      · refine ⟨?_, fun h => absurd h (by omega)⟩
        rw [hr, hstep2, hstep]
        exact frame_trans (frame_pc c _) (frame_pc _ _)
  | @more r x s u t m n test body rest ihb ihr =>
    intro P ω c pc hAt0 hpc hv
    subst hv
    have hcode : (Block.loop r x).code pc =
        Instr.bltz r (pc+2) :: Instr.jmp (pc+(3+x.size)) ::
          (x.code (pc+2) ++ [Instr.jmp pc]) := rfl
    have hAt : DynApproxIdx.Main.RangeTree.RAM.At P pc (Instr.bltz r (pc+2) ::
        Instr.jmp (pc+(3+x.size)) :: (x.code (pc+2) ++ [Instr.jmp pc])) := by
      rw [← hcode]; exact hAt0
    have hget : P[c.pc]? = some (Instr.bltz r (pc+2)) := by
      rw [hpc]; exact rat_head hAt
    have h2 := rat_tail (rat_tail hAt)
    have e2 : pc + 1 + 1 = pc + 2 := by omega
    rw [e2] at h2
    have hAtx : DynApproxIdx.Main.RangeTree.RAM.At P (pc+2) (x.code (pc+2)) := rat_left h2
    have hback : P[pc + 2 + x.size]? = some (Instr.jmp pc) := by
      have := rat_head (rat_right h2)
      simpa [code_length] using this
    have hstep : step P ω c = { c with pc := pc + 2 } := step_bltz_true P ω c hget test
    have hnr0 : ∀ i, P[c.pc]? ≠ some (Instr.coin i) := by
      intro i hi; rw [hget] at hi; cases hi
    obtain ⟨p1, v1, c1, f1⟩ := ihb P ω { c with pc := pc + 2 } (pc+2) hAtx rfl rfl
    have hjpc : P[(run P ω { c with pc := pc + 2 } m).pc]? = some (Instr.jmp pc) := by
      rw [p1]; exact hback
    have hjstep : step P ω (run P ω { c with pc := pc + 2 } m) =
        { run P ω { c with pc := pc + 2 } m with pc := pc } := step_jmp P ω _ hjpc
    obtain ⟨p2, v2, c2, f2⟩ := ihr P ω { run P ω { c with pc := pc + 2 } m with pc := pc } pc hAt0
      rfl (by show view (run P ω { c with pc := pc + 2 } m) = u; exact v1)
    have hfr : LinkFrame k c
        { run P ω { c with pc := pc + 2 } m with pc := pc } :=
      frame_trans (frame_trans (frame_pc c _) (f1 m le_rfl).1) (frame_pc _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact p2
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact v2
    · rw [run_add', run_succ_right, run_one_then, hstep, hjstep]; exact c2.trans c1
    · intro j hj
      rcases Nat.lt_or_ge j (1 + m + 1) with hjA | hjC
      · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · subst hj0
          exact ⟨frame_refl k c, fun _ => hnr0⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
          obtain ⟨hf, hnr⟩ := f1 j' (by omega)
          rw [run_one_then, hstep]
          refine ⟨frame_trans (frame_pc c _) hf, fun _ => ?_⟩
          by_cases hjj : j' < m
          · exact hnr hjj
          · have hjm : j' = m := by omega
            rw [hjm]
            intro i hi
            rw [hjpc] at hi
            cases hi
      · obtain ⟨j', rfl⟩ : ∃ j', j = (1 + m + 1) + j' := ⟨j - (1 + m + 1), by omega⟩
        obtain ⟨hf, hnr⟩ := f2 j' (by omega)
        rw [run_add', run_succ_right, run_one_then, hstep, hjstep]
        exact ⟨frame_trans hfr hf, fun hlt => hnr (by omega)⟩
end DynApproxIdx.Main.IndexEntry.QueryRecovery
namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op

theorem expr_deg_pos (e : Expr) : 1 ≤ e.degree := by
  induction e <;> simp only [Expr.degree] <;> omega

theorem bin_bound (op : RangeTree.RAM.Op) {x y z : ℕ} (hx : x< z) (hy : y< z) :
    op.nat x y < z^2 := by
  have bx : x < z^2 := by nlinarith
  have by' : y < z^2 := by nlinarith
  cases op <;> simp only [RangeTree.RAM.Op.nat]
  · change x+y < _;nlinarith
  · exact lt_of_le_of_lt (Nat.sub_le _ _) bx
  · change x*y < _;nlinarith
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) bx
  · exact lt_of_le_of_lt (Nat.mod_le _ _) bx
  · exact lt_of_le_of_lt (min_le_left _ _) bx
  · unfold Nat.pair;split <;> nlinarith

theorem expr_cap_bound (e : Expr) {R : ℕ} (hR : 1≤ R) (m : ℕ → ℕ) (he : e.small R m) :
    e.eval m < R^e.degree := by
  induction e with
  | lit => simpa only [Expr.eval,Expr.degree,pow_one] using (show _ < R from he)
  | reg => simpa only [Expr.eval,Expr.degree,pow_one] using he.2
  | load a _ => exact lt_of_lt_of_le he.2.2 (by simpa only [Expr.degree,pow_one] using Nat.pow_le_pow_right hR (expr_deg_pos a))
  | bin op a b ia ib =>
    rw [Expr.degree,Nat.mul_comm,pow_mul]
    exact bin_bound op ((ia he.1).trans_le (Nat.pow_le_pow_right hR (le_max_left ..)))
      ((ib he.2).trans_le (Nat.pow_le_pow_right hR (le_max_right ..)))

theorem expr_half (e : Expr) (σ w : ℕ) (m : ℕ → ℕ) (he : e.small (cap σ) m)
    (hw : 8*(e.degree+1)*Nat.clog 2 (σ+3) ≤ w) : e.eval m < 2^(w-1) ∧ 2 ≤ w := by
  have hn := Nat.le_pow_clog (by decide : 1<2) (σ+3)
  have hc := Nat.clog_pos (by decide : 1<2) (by omega : 1< σ+3)
  rw [Nat.mul_add, Nat.add_mul] at hw
  refine ⟨(expr_cap_bound e (R:=cap σ) (by change 0 < (σ+3)^8; positivity) m he).trans_le ?_,by omega⟩
  unfold cap
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn 8) e.degree)
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm (Nat.clog ..)]
  omega
end DynApproxIdx.Main.IndexEntry.QueryRecovery
namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op
open DynBrooks
variable {w : ℕ}
theorem expr_msb_sub_lt (hw : 1 ≤ w) (x y : BitVec w) (hx : x.toNat < 2 ^ (w - 1))
    (hy : y.toNat < 2 ^ (w - 1)) : (x - y).msb = decide (x.toNat < y.toNat) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hx' := x.isLt
  have hy' := y.isLt
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub]
  apply decide_eq_decide.mpr
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega
  · have e : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega

set_option maxHeartbeats 1400000
private theorem op_exec (D : Set ℕ) (o : RangeTree.RAM.Op) (r : ℕ) (v : State w)
    (hr : r+3 ≤ 128) (hw : 2 ≤ w)
    (hx : (v.mem r).toNat < 2^(w-1)) (hy : (v.mem (r+1)).toNat < 2^(w-1))
    (ho : o.nat (v.mem r).toNat (v.mem (r+1)).toNat < 2^(w-1)) :
    ∃ u n, SExec w D (o.emit r) v n u ∧ n ≤ (o.emit r).size ∧
    u.input = v.input ∧ u.output = v.output ∧ (∀ i, i < r ∨ r+3 ≤ i → u.mem i = v.mem i) ∧
    (u.mem r).toNat = o.nat (v.mem r).toNat (v.mem (r+1)).toNat := by
  have hp : 2^w = 2*2^(w-1) := by rw [← pow_succ']; congr 1; omega
  have test := expr_msb_sub_lt (by omega) _ _ hx hy
  cases o <;> simp only [RangeTree.RAM.Op.emit,RangeTree.RAM.Op.nat] at *
  case add =>
    refine ⟨_,_, (.prim (by simp [PrimSafe]; omega) rfl), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
    · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
    · simp [put,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_udiv,BitVec.toNat_umod] <;> rw [Nat.mod_eq_of_lt (by omega)]
  case mul =>
    change (v.mem r).toNat * (v.mem (r+1)).toNat < _ at ho
    refine ⟨_,_, (.prim (by simp [PrimSafe]; omega) rfl), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
    · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
    · simp [put,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_udiv,BitVec.toNat_umod] <;> rw [Nat.mod_eq_of_lt (by omega)]
  case div =>
    refine ⟨_,_, (.prim (by simp [PrimSafe]; omega) rfl), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
    · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
    · simp [put,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_udiv,BitVec.toNat_umod] <;> rfl
  case mod =>
    refine ⟨_,_, (.prim (by simp [PrimSafe]; omega) rfl), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
    · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
    · simp [put,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_udiv,BitVec.toNat_umod] <;> rfl
  case sub =>
    by_cases h : (v.mem r).toNat < (v.mem (r+1)).toNat
    · skip
      refine ⟨_,_, .seq (.prim (by simp [PrimSafe]; omega) rfl) (.yes (by simp [put,test,h]) (.prim (by simp [PrimSafe]; omega) rfl)), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
      · simp [put,Nat.sub_eq_zero_of_le h.le]
    · skip
      refine ⟨_,_, .seq (.prim (by simp [PrimSafe]; omega) rfl) (.no (by simp [put,test,h]) (.skip _)), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
      · simp only [put,Function.update_self,BitVec.toNat_sub]; rw [show 2^w - (v.mem (r+1)).toNat + (v.mem r).toNat = (v.mem r).toNat - (v.mem (r+1)).toNat + 2^w by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]; rfl
  case min =>
    by_cases h : (v.mem r).toNat < (v.mem (r+1)).toNat
    · skip
      refine ⟨_,_, .seq (.prim (by simp [PrimSafe]; omega) rfl) (.yes (by simp [put,test,h]) (.skip _)), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
      · simp [put,Nat.min_def] <;> omega
    · skip
      refine ⟨_,_, .seq (.prim (by simp [PrimSafe]; omega) rfl) (.no (by simp [put,test,h]) (.prim (by simp [PrimSafe]; omega) rfl)), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
      · simp [put,show Nat.min (v.mem r).toNat (v.mem (r+1)).toNat = (v.mem (r+1)).toNat from min_eq_right (by omega)]
  case pair =>
    by_cases h : (v.mem r).toNat < (v.mem (r+1)).toNat
    · unfold Nat.pair at ho ⊢; rw [if_pos h] at ho ⊢
      refine ⟨_,_, .seq (.prim (by simp [PrimSafe]; omega) rfl) (.yes (by simp [put,test,h]) (.seq (.prim (by simp [PrimSafe]; omega) rfl) (.prim (by simp [PrimSafe]; omega) rfl))), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
      · simp [put,BitVec.toNat_mul,BitVec.toNat_add,Nat.mod_add_mod]; rw [Nat.mod_eq_of_lt (by omega)]
    · unfold Nat.pair at ho ⊢; rw [if_neg h] at ho ⊢
      refine ⟨_,_, .seq (.prim (by simp [PrimSafe]; omega) rfl) (.no (by simp [put,test,h]) (.seq (.prim (by simp [PrimSafe]; omega) rfl) (.seq (.prim (by simp [PrimSafe]; omega) rfl) (.seq (.prim (by simp [PrimSafe]; omega) rfl) (.skip _))))), by simp [Block.size,seqs], rfl,rfl,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,show i ≠ r+2 by omega]
      · simp [put,BitVec.toNat_mul,BitVec.toNat_add,Nat.mod_add_mod]; rw [Nat.mod_eq_of_lt (by omega)]

private theorem literal_exec (D : Set ℕ) (r : ℕ) (v : State w)
    (hr : r+2 ≤ 128) (hw : 2 ≤ w) (x : ℕ) (hx : x < 2^w) :
    ∃ u n, SExec w D (constCode r x) v n u ∧ n ≤ (constCode r x).size ∧
    u.input = v.input ∧ u.output = v.output ∧ (∀ i, i < r ∨ r+2 ≤ i → u.mem i = v.mem i) ∧
    (u.mem r).toNat = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [constCode]
    split
    · subst x
      exact ⟨_,_,.prim (by exact (show r < 128 by omega)) rfl,le_rfl,rfl,rfl,
        fun i hi => by simp [put,show i ≠ r by omega],by simp [put]⟩
    split
    · subst x
      exact ⟨_,_,.prim (by exact (show r < 128 by omega)) rfl,le_rfl,rfl,rfl,
        fun i hi => by simp [put,show i ≠ r by omega],by simp [put,BitVec.toNat_one (show 0 < w by omega)]⟩
    obtain ⟨s,m,e,l,si,so,f,u⟩ := ih (x/2) (by omega) (by omega)
    have h : (s.mem r + s.mem r).toNat = x/2+x/2 := by
      rw [BitVec.toNat_add,u,Nat.mod_eq_of_lt (by omega)]
    split
    · refine ⟨_,_,.seq e (.seq (.prim (by simp [PrimSafe]; omega) rfl)
        (.seq (.prim (by simp [PrimSafe]; omega) rfl) (.prim (by simp [PrimSafe]; omega) rfl))),
        by simp [Block.size]; omega,si,so,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,show i ≠ r+1 by omega,f i hi]
      · simp only [put,Function.update_self,Function.update_of_ne (show r ≠ r+1 by omega)]
        rw [BitVec.toNat_add,h,show (1 : BitVec w).toNat = 1 by simp [BitVec.toNat_one (show 0 < w by omega)],Nat.mod_eq_of_lt (by omega)]
        omega
    · refine ⟨_,_,.seq e (.seq (.prim (by simp [PrimSafe]; omega) rfl) (.skip _)),
        by simp [Block.size]; omega,si,so,?_,?_⟩
      · intro i hi; simp [put,show i ≠ r by omega,f i hi]
      · simp only [put,Function.update_self,h]; omega

private theorem need_pos (e : Expr) : 0 < e.need := by
  induction e <;> simp only [Expr.need] <;> omega

theorem expr_exec (D : Set ℕ) (e : Expr) (r σ w : ℕ) (s : NatState) (v : State w)
    (hr : 64 ≤ r) (hm : r+e.need ≤ 128) (hv : Matches s v)
    (he : e.small (cap σ) s.mem) (hw : 8*(e.degree+1)*Nat.clog 2 (σ+3) ≤ w) :
    ∃ u n, SExec w D (e.emit r) v n u ∧ n ≤ (e.emit r).size ∧
      u.input = v.input ∧ u.output = v.output ∧ (∀ i, i < r ∨ r+e.need ≤ i → u.mem i = v.mem i) ∧
      (u.mem r).toNat = e.eval s.mem ∧ e.eval s.mem < 2^(w-1) := by
  have recHalf := expr_half
  induction e generalizing r v with
  | lit x =>
    obtain ⟨hx,hw2⟩ := recHalf (.lit x) σ w s.mem he hw
    change x < _ at hx
    obtain ⟨u,n,h,b,i,o,f,t⟩ := literal_exec D r v hm hw2 x
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    exact ⟨u,n,h,b,i,o,f,t,hx⟩
  | reg a =>
    obtain ⟨hx,_⟩ := recHalf (.reg a) σ w s.mem he hw
    simp only [Expr.need] at hm
    refine ⟨_,_,.prim (by exact (show r < 128 by omega)) rfl,le_rfl,rfl,rfl,?_,?_,hx⟩
    · intro i hi; simp only [Expr.need] at hi; simp [put,show i ≠ r by omega]
    · simp only [put,Function.update_self]; exact hv.mem _ he.1
  | load a ih =>
    obtain ⟨hx,_⟩ := recHalf (.load a) σ w s.mem he hw
    obtain ⟨u,n,e,b,i,o,f,t,_⟩ := ih r v hr hm hv he.1 hw
    simp only [Expr.emit, Expr.need, Block.size]
    refine ⟨_,_,.seq e (.prim (by simp [PrimSafe]; have := need_pos a; change r+a.need ≤ _ at hm; omega) rfl),
      by omega,i,o,?_,?_,hx⟩
    · intro j hj; have := need_pos a; simp [put,show j ≠ r by omega,f j hj]
    · simp only [put,Function.update_self,t,Expr.eval]
      have hext := he.2.1
      unfold Outside at hext
      change r+a.need ≤ _ at hm
      rw [f _ (by omega),hv.mem _ he.2.1]
  | bin op a b ia ib =>
    obtain ⟨hx,hw2⟩ := recHalf (.bin op a b) σ w s.mem he hw
    simp only [Expr.need,Expr.degree] at hm hw
    have wide (k : ℕ) (hk : k ≤ max a.degree b.degree) :
        8*(k+1)*Nat.clog 2 (σ+3) ≤ w := le_trans (Nat.mul_le_mul_right _ (by omega)) hw
    obtain ⟨u,m,ea,ca,ina,outa,fa,ta,ha⟩ :=
      ia r v hr (by omega) hv he.1 (wide _ (le_max_left ..))
    have hu : Matches s u := by
      refine ⟨?_,ina.trans hv.input,outa.trans hv.output⟩
      intro j hj
      rw [fa j (by unfold Outside at hj; omega),hv.mem _ hj]
    obtain ⟨z,n,eb,cb,inb,outb,fb,tb,hb⟩ :=
      ib (r+1) u (by omega) (by omega) hu he.2 (wide _ (le_max_right ..))
    have tz : (z.mem r).toNat = a.eval s.mem := by rw [fb r (by omega),ta]
    obtain ⟨y,k,ec,cc,inc,outc,fc,tc⟩ :=
      op_exec D op r z (by omega) hw2 (by rw [tz]; exact ha) (by rw [tb]; exact hb)
        (by rw [tz,tb]; exact hx)
    simp only [Expr.emit,Expr.need,Block.size]
    refine ⟨y,_,.seq ea (.seq eb ec),by omega,inc.trans (inb.trans ina),outc.trans (outb.trans outa),
      ?_,?_,hx⟩
    · intro j hj; rw [fc j (by omega),fb j (by omega),fa j (by omega)]
    · rw [tc,tz,tb]; rfl

end DynApproxIdx.Main.IndexEntry.QueryRecovery
namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op
open DynBrooks
variable {w σ : ℕ}
def ExprTrace : Prop :=
  ∀ (D : Set ℕ) (e : Expr) (r σ w : ℕ) (s : NatState) (v : State w) (_ : 64 ≤ r) (_ : r+e.need ≤ 128)
    (_ : Matches s v) (_ : e.small (cap σ) s.mem) (_ : 8*(e.degree+1)*Nat.clog 2 (σ+3) ≤ w),
    ∃ u n, SExec w D (e.emit r) v n u ∧ n ≤ (e.emit r).size ∧ u.input = v.input ∧ u.output = v.output ∧
      (∀ i, i < r ∨ r+e.need ≤ i → u.mem i = v.mem i) ∧ (u.mem r).toNat = e.eval s.mem ∧ e.eval s.mem < 2^(w-1)

def Wide (σ w d : ℕ) := 8*(d+1)*Nat.clog 2 (σ+3) ≤ w
theorem Wide.smaller {a b : ℕ} (h : Wide σ w b) (hab : a≤ b) : Wide σ w a :=
  (Nat.mul_le_mul_right _ (by omega : 8*(a+1) ≤ 8*(b+1))).trans h

theorem Wide.cap_le {a : ℕ} (h : Wide σ w a) : cap σ ≤ 2^w := by
  have hw := h.smaller (Nat.zero_le _)
  unfold Wide at hw
  have hn := Nat.le_pow_clog (by decide : 1<2) (σ+3)
  unfold cap
  refine (Nat.pow_le_pow_left hn 8).trans ?_
  rw [←pow_mul,Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide) hw

theorem match_put {s : NatState} {v : State w} {i n : ℕ} {x : BitVec w}
    (h : Matches s v) (he : x.toNat=n) : Matches (s.put i n) (put v i x) := by
  refine ⟨?_,h.input,h.output⟩
  intro j hj
  by_cases eq : j=i
  · subst j;simp [put,NatState.put,he]
  · simpa [put,NatState.put,eq] using h.mem j hj

theorem expr_trace (E : ExprTrace) (D : Set ℕ) {e : Expr} {r : ℕ} {s : NatState} {v : State w}
    (hr : 64 ≤ r) (hm : r+e.need ≤ 128) (hv : Matches s v) (he : e.small (cap σ) s.mem)
    (hw : Wide σ w e.degree) :
    ∃ u n, SExec w D (e.emit r) v n u ∧ Matches s u ∧ (u.mem r).toNat=e.eval s.mem ∧
      e.eval s.mem < 2^(w-1) ∧ (r=65 → u.mem 64=v.mem 64) := by
  obtain ⟨u,n,ex,_,i,o,f,z,l⟩ := E D e r σ w s v hr hm hv he hw
  refine ⟨u,n,ex,⟨?_,i.trans hv.input,o.trans hv.output⟩,z,l,fun eq=>f _ (.inl (by omega))⟩
  intro j hj
  unfold Outside at hj
  rw [f j (by omega)]
  exact hv.mem j hj
theorem msb_sub_lt (hw : 1 ≤ w) (x y : BitVec w) (hx : x.toNat < 2 ^ (w - 1))
    (hy : y.toNat < 2 ^ (w - 1)) : (x - y).msb = decide (x.toNat < y.toNat) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hx' := x.isLt
  have hy' := y.isLt
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub]
  apply decide_eq_decide.mpr
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega
  · have e : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro _ <;> omega

theorem test_trace (E : ExprTrace) (D : Set ℕ) {a b : Expr} {s : NatState} {v : State w}
    (room : 64+a.need≤128 ∧ 65+b.need≤128) (hv : Matches s v)
    (ok : a.small (cap σ) s.mem ∧ b.small (cap σ) s.mem)
    (hw : Wide σ w (max a.degree b.degree)) :
    ∃ u n, SExec w D (testCode a b) v n u ∧ Matches s u ∧
      (u.mem 64).msb = decide (a.eval s.mem < b.eval s.mem) := by
  obtain ⟨x,m,ex,mx,xe,xl,_⟩ := expr_trace E D (by decide) room.1 hv ok.1 (hw.smaller (le_max_left ..))
  obtain ⟨y,n,ey,my,ye,yl,yf⟩ := expr_trace E D (by decide) room.2 mx ok.2 (hw.smaller (le_max_right ..))
  have h64 := (congrArg BitVec.toNat (yf rfl)).trans xe
  have pos : 1≤ w := by
    have h := hw.cap_le
    by_contra! bad
    rw [show w=0 by omega,pow_zero] at h
    exact absurd h (not_le.mpr (lt_of_lt_of_le (by decide : 1 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)))
  refine ⟨put y 64 (y.mem 64-y.mem 65),_,.seq ex (.seq ey (.prim (op:=.sub 64 64 65) (by change 64<128;decide) rfl)),⟨?_,my.input,my.output⟩,?_⟩
  · intro j hj
    unfold Outside at hj
    simpa [put,show j≠64 by omega] using my.mem j hj
  · simp only [put,Function.update_self]
    rw [msb_sub_lt pos _ _ (by omega) (by omega),h64,ye]

end DynApproxIdx.Main.IndexEntry.QueryRecovery

namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
open RangeTree.RAM hiding Op
open DynBrooks
variable {w σ : ℕ}
theorem tracked_emit (E : ExprTrace) {D : Set ℕ} {cmd : Cmd} {s t : NatState} {n : ℕ}
    (h : TExec (cap σ) D cmd s n t) (room : cmd.room) (hw : Wide σ w cmd.degree)
    {v : State w} (hv : Matches s v) : ∃ u m, SExec w D cmd.emit v m u ∧ Matches t u := by
  induction h generalizing v with
  | skip => exact ⟨v,0,.skip _,hv⟩
  | @set r e s ok =>
    obtain ⟨x,m,ex,mx,xe,_⟩ := expr_trace E D (by decide) room.2 hv ok hw
    exact ⟨_,_,.seq ex (.prim (op:=.copy r 64) (by change r<128;exact lt_trans room.1 (by decide)) rfl),match_put mx xe⟩
  | @store a e s ha ext inD he =>
    change Wide σ w (max a.degree e.degree) at hw
    obtain ⟨x,m,ex,mx,xe,_⟩ := expr_trace E D (by decide) room.1 hv ha (hw.smaller (le_max_left ..))
    obtain ⟨y,n,ey,my,ye,_,yf⟩ := expr_trace E D (by decide) room.2 mx he (hw.smaller (le_max_right ..))
    have h64 := (congrArg BitVec.toNat (yf rfl)).trans xe
    have safe : PrimSafe D (.store 64 65) y := by
      rw [PrimSafe,h64];exact inD.imp_left (fun h => by omega)
    rw [←h64]
    exact ⟨_,_,.seq ex (.seq ey (.prim (op:=.store 64 65) safe rfl)),match_put my ye⟩
  | @read r s x xs hx bound =>
    have h : v.input=x::xs := hv.input.trans hx
    have fit : (BitVec.ofNat w x).toNat=x := by simp [Nat.mod_eq_of_lt (bound.trans_le hw.cap_le)]
    refine ⟨{put v r (BitVec.ofNat w x) with input:=xs},_,.prim (op:=.read r)
      (by change r<128;exact lt_trans (show r<64 from room) (by decide))
      (by simp [Prim.eval,h]),⟨(match_put hv fit (i:=r)).mem,rfl,hv.output⟩⟩
  | @write e s ok =>
    obtain ⟨x,m,ex,mx,xe,_⟩ := expr_trace E D (by decide) room hv ok hw
    exact ⟨{x with output:=x.output++[(x.mem 64).toNat]},_,.seq ex (.prim (op:=.write 64) trivial rfl),
      ⟨mx.mem,mx.input,by simp [xe,mx.output]⟩⟩
  | seq _ _ il ir =>
    rw [Cmd.degree] at hw
    obtain ⟨x,m,ex,mx⟩ := il room.1 (hw.smaller (le_max_left ..)) hv
    obtain ⟨y,n,ey,my⟩ := ir room.2 (hw.smaller (le_max_right ..)) mx
    exact ⟨_,_,.seq ex ey,my⟩
  | yes ok lt _ ih =>
    rw [Cmd.degree] at hw
    obtain ⟨x,m,ex,mx,test⟩ := test_trace E D room.1 hv ok (hw.smaller (le_max_left ..))
    obtain ⟨y,n,ey,my⟩ := ih room.2.1 ((hw.smaller (le_max_right ..)).smaller (le_max_left ..)) mx
    exact ⟨_,_,.seq ex (.yes (test.trans (decide_eq_true lt)) ey),my⟩
  | no ok ge _ ih =>
    rw [Cmd.degree] at hw
    obtain ⟨x,m,ex,mx,test⟩ := test_trace E D room.1 hv ok (hw.smaller (le_max_left ..))
    obtain ⟨y,n,ey,my⟩ := ih room.2.2 ((hw.smaller (le_max_right ..)).smaller (le_max_right ..)) mx
    exact ⟨_,_,.seq ex (.no (test.trans (decide_eq_false (not_lt.mpr ge))) ey),my⟩
  | stop ok ge =>
    rw [Cmd.degree] at hw
    obtain ⟨x,m,ex,mx,test⟩ := test_trace E D room.1 hv ok (hw.smaller (le_max_left ..))
    exact ⟨_,_,.seq ex (.stop (test.trans (decide_eq_false (not_lt.mpr ge)))),mx⟩
  | more ok lt _ _ il ir =>
    have hw' := hw
    rw [Cmd.degree] at hw'
    obtain ⟨x,m,ex,mx,test⟩ := test_trace E D room.1 hv ok (hw'.smaller (le_max_left ..))
    obtain ⟨y,n,ey,my⟩ := il room.2 (hw'.smaller (le_max_right ..)) mx
    obtain ⟨z,k,ez,mz⟩ := ir room hw my
    rw [Cmd.emit] at ez
    cases ez with
    | seq front rest => exact ⟨_,_,.seq ex (.more (test.trans (decide_eq_true lt)) (.seq ey front) rest),mz⟩

theorem traced_link (link : CommandLinkSpec) (E : ExprTrace) : TracedLinkSpec := by
  intro cmd room σ w wide D s t n h P ω pc c entry code start
  obtain ⟨k,bnd,exit',mt,inside,_⟩ := link cmd room σ w wide s t n h.toBEval P ω pc c entry code start
  obtain ⟨u,m,ex,_⟩ := tracked_emit E h room wide start
  obtain ⟨pc',_,_,frame⟩ := sexec_run ex P ω c pc code entry rfl
  have le : k≤ m := by
    by_contra! bad
    exact (ne_of_lt (inside m bad).2.1) pc'
  exact ⟨k,bnd,exit',mt,inside,fun j hj => (frame j (hj.trans le)).1⟩
end DynApproxIdx.Main.IndexEntry.QueryRecovery

namespace DynApproxIdx.Main.IndexEntry.QueryRecovery
theorem traced_link_of_command_link (link : CommandLinkSpec) : TracedLinkSpec :=
  traced_link link expr_exec
end DynApproxIdx.Main.IndexEntry.QueryRecovery

namespace DynApproxIdx.Main.RangeTree.RAM.Delete
theorem erase_of_command_link (link : CommandLinkSpec) : LiveCalls.EraseSpec :=
  physical_erase (traced_link_of_command_link link)
end DynApproxIdx.Main.RangeTree.RAM.Delete

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree

theorem BRun.mono {R : ℕ} {c : Cmd} {s : NatState} {B B' : ℕ} {post : NatState → Prop}
    (h : BRun R c s B post) (hB : B ≤ B') : BRun R c s B' post := by
  obtain ⟨n, t, he, hn, hp⟩ := h
  exact ⟨n, t, he, le_trans hn hB, hp⟩

theorem BRun.post {R : ℕ} {c : Cmd} {s : NatState} {B : ℕ} {P Q : NatState → Prop}
    (h : BRun R c s B P) (hPQ : ∀ t, P t → Q t) : BRun R c s B Q := by
  obtain ⟨n, t, he, hn, hp⟩ := h
  exact ⟨n, t, he, hn, hPQ t hp⟩

theorem BRun.skip {R : ℕ} {s : NatState} {post : NatState → Prop} (h : post s) :
    BRun R .skip s 0 post :=
  ⟨0, s, Executes.skip s, le_refl _, h⟩

theorem BRun.set {R : ℕ} {r : ℕ} {e : Expr} {s : NatState} {post : NatState → Prop}
    (ok : e.small R s.mem) (h : post (s.put r (e.eval s.mem))) :
    BRun R (.set r e) s 1 post :=
  ⟨1, _, Executes.set ok, le_refl _, h⟩

theorem BRun.seq {R : ℕ} {a b : Cmd} {s : NatState} {B1 B2 : ℕ}
    {mid post : NatState → Prop}
    (h1 : BRun R a s B1 mid) (h2 : ∀ u, mid u → BRun R b u B2 post) :
    BRun R (.seq a b) s (B1 + B2) post := by
  obtain ⟨n, u, he, hn, hu⟩ := h1
  obtain ⟨m, t, he2, hm, ht⟩ := h2 u hu
  exact ⟨n + m, t, Executes.seq he he2, by omega, ht⟩

theorem BRun.ifYes {R : ℕ} {a b : Expr} {x y : Cmd} {s : NatState} {B : ℕ}
    {post : NatState → Prop}
    (ha : a.small R s.mem) (hb : b.small R s.mem) (hlt : a.eval s.mem < b.eval s.mem)
    (h : BRun R x s B post) : BRun R (.ifLt a b x y) s (1 + B) post := by
  obtain ⟨n, t, he, hn, hp⟩ := h
  exact ⟨1 + n, t, Executes.yes ⟨ha, hb⟩ hlt he, by omega, hp⟩

theorem BRun.ifNo {R : ℕ} {a b : Expr} {x y : Cmd} {s : NatState} {B : ℕ}
    {post : NatState → Prop}
    (ha : a.small R s.mem) (hb : b.small R s.mem) (hle : b.eval s.mem ≤ a.eval s.mem)
    (h : BRun R y s B post) : BRun R (.ifLt a b x y) s (1 + B) post := by
  obtain ⟨n, t, he, hn, hp⟩ := h
  exact ⟨1 + n, t, Executes.no ⟨ha, hb⟩ hle he, by omega, hp⟩

theorem BRun.while_rule {R : ℕ} (a b : Expr) (x : Cmd) (inv : NatState → Prop)
    (μ : NatState → ℕ) (Bd : ℕ)
    (hsmall : ∀ s, inv s → a.small R s.mem ∧ b.small R s.mem)
    (hbody : ∀ s, inv s → a.eval s.mem < b.eval s.mem →
      BRun R x s Bd (fun t => inv t ∧ μ t < μ s)) :
    ∀ (k : ℕ) (s : NatState), inv s → μ s ≤ k →
      BRun R (.whileLt a b x) s (k * (1 + Bd) + 1)
        (fun t => inv t ∧ b.eval t.mem ≤ a.eval t.mem) := by
  intro k
  induction k with
  | zero =>
    intro s hs hμ
    obtain ⟨ha, hb⟩ := hsmall s hs
    by_cases hlt : a.eval s.mem < b.eval s.mem
    · obtain ⟨n, t, he, hn, ht, hdec⟩ := hbody s hs hlt
      omega
    · exact ⟨1, s, Executes.stop ⟨ha, hb⟩ (by omega), by simp, hs, by omega⟩
  | succ k ih =>
    intro s hs hμ
    obtain ⟨ha, hb⟩ := hsmall s hs
    by_cases hlt : a.eval s.mem < b.eval s.mem
    · obtain ⟨m, u, he, hm, hu, hdec⟩ := hbody s hs hlt
      obtain ⟨n, t, he2, hn, ht⟩ := ih u hu (by omega)
      refine ⟨1 + m + n, t, Executes.more ⟨ha, hb⟩ hlt he he2, ?_, ht⟩
      have : (k + 1) * (1 + Bd) = k * (1 + Bd) + (1 + Bd) := by ring
      omega
    · exact ⟨1, s, Executes.stop ⟨ha, hb⟩ (by omega), by nlinarith, hs, by omega⟩

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def Agree (s : NatState) (m : ℕ → ℕ) : Prop := ∀ j, (j < 28 ∨ 31 ≤ j) → m j = s.mem j

def Frame (s t : NatState) : Prop :=
  t.input = s.input ∧ t.output = s.output ∧ Agree s t.mem

theorem Agree.put {s : NatState} {m : ℕ → ℕ} (h : Agree s m) {i : ℕ}
    (hi : 28 ≤ i ∧ i < 31) (x : ℕ) : Agree s (Function.update m i x) := by
  intro j hj
  have hne : j ≠ i := by omega
  rw [Function.update_of_ne hne]
  exact h j hj

def gapPot (g : ℕ) : ℕ := if g = 0 then 0 else Nat.log 2 g + 1

theorem gapPot_le_of_lt_pow {g k : ℕ} (h : g < 2 ^ k) : gapPot g ≤ k := by
  unfold gapPot
  split_ifs with h0
  · omega
  · have := Nat.log_lt_of_lt_pow h0 h
    omega

theorem gapPot_lt_of_half {g g' : ℕ} (hg : 0 < g) (h : g' ≤ g / 2) : gapPot g' < gapPot g := by
  unfold gapPot
  have hg0 : g ≠ 0 := by omega
  rw [if_neg hg0]
  by_cases h0 : g' = 0
  · rw [if_pos h0]; omega
  · rw [if_neg h0]
    have h1 : Nat.log 2 g' ≤ Nat.log 2 (g / 2) := Nat.log_mono_right h
    have h2 : Nat.log 2 (g / 2) = Nat.log 2 g - 1 := Nat.log_div_base 2 g
    have h4 : 1 ≤ Nat.log 2 g := by
      have : 2 ≤ g := by omega
      exact Nat.log_pos (by norm_num) this
    omega

def LBInv (s : NatState) (L T : ℕ) (K : ℕ → ℕ) (t : NatState) : Prop :=
  ∃ lo hi, t.mem 28 = lo ∧ t.mem 29 = hi ∧ lo ≤ hi ∧ hi ≤ L ∧ (∀ j < lo, K j < T) ∧
    (∀ j, hi ≤ j → j < L → T ≤ K j) ∧ Frame s t

def LBMu (t : NatState) : ℕ := gapPot (t.mem 29 - t.mem 28)

theorem mid_small (R : ℕ) (m : ℕ → ℕ) (h28 : m 28 < R) (h29 : m 29 < R) (h2 : 2 < R) :
    (((reg 28 + reg 29) / 2 : Expr)).small R m := by
  show Expr.small R m (.bin .div (.bin .add (.reg 28) (.reg 29)) (.lit 2))
  simp [Expr.small, Outside] <;> omega

theorem succ_small (R : ℕ) (m : ℕ → ℕ) (h30 : m 30 < R) (h1 : 1 < R) :
    (((reg 30 + 1 : Expr))).small R m := by
  show Expr.small R m (.bin .add (.reg 30) (.lit 1))
  simp [Expr.small, Outside] <;> omega

theorem reg_small (R : ℕ) (m : ℕ → ℕ) (i : ℕ) (hi : i < 64) (h : m i < R) :
    (reg i : Expr).small R m := by
  show Outside 64 i ∧ m i < R
  exact ⟨Or.inl hi, h⟩

theorem lowerBound_inrange (R : ℕ) (hR : 3 ≤ R) (len threshold : Expr) (key : Expr → Expr)
    (K : ℕ → ℕ) (L T k : ℕ) (s : NatState)
    (hL : L < R) (hk : L < 2 ^ k)
    (hlen : ∀ m, Agree s m → len.small R m ∧ len.eval m = L)
    (hthr : ∀ m, Agree s m → threshold.small R m ∧ threshold.eval m = T)
    (hkey : ∀ m, Agree s m → ∀ e : Expr, e.small R m → e.eval m < L →
      (key e).small R m ∧ (key e).eval m = K (e.eval m))
    (hmono : ∀ i j, i ≤ j → j < L → K i ≤ K j) :
    BRun R (lowerBound len threshold key) s (4 * k + 3)
      (fun t => ∃ r, r ≤ L ∧ t.mem 28 = r ∧ (∀ j < r, K j < T) ∧
        (∀ j, r ≤ j → j < L → T ≤ K j) ∧ Frame s t) := by
  have hs0 : Agree s s.mem := fun j _ => rfl
  
  have hbody : ∀ t, LBInv s L T K t → (reg 28 : Expr).eval t.mem < (reg 29 : Expr).eval t.mem →
      BRun R (cmds [.set 30 ((reg 28 + reg 29) / 2),
        .ifLt (key (reg 30)) threshold (.set 28 (reg 30 + 1)) (.set 29 (reg 30))]) t 3
        (fun t' => LBInv s L T K t' ∧ LBMu t' < LBMu t) := by
    intro t hinv hlt
    obtain ⟨lo, hi, h28, h29, hlh, hhL, hlo, hhi, hfr⟩ := hinv
    have hlt' : lo < hi := by
      have : t.mem 28 < t.mem 29 := hlt
      omega
    refine BRun.mono (BRun.seq (B1 := 1) (B2 := 2 + 0)
      (mid := fun u => u = t.put 30 ((t.mem 28 + t.mem 29) / 2))
      (BRun.set (mid_small R t.mem (by omega) (by omega) (by omega)) rfl) ?_) (by omega)
    intro u hu
    subst hu
    generalize hm : (t.mem 28 + t.mem 29) / 2 = mid
    have hm' : mid = (lo + hi) / 2 := by rw [← hm, h28, h29]
    have hmidL : mid < hi := by omega
    have hA1 : Agree s (t.put 30 mid).mem := Agree.put hfr.2.2 ⟨by omega, by omega⟩ mid
    have hm30 : (t.put 30 mid).mem 30 = mid := by simp [NatState.put]
    have hsm : (reg 30 : Expr).small R (t.put 30 mid).mem :=
      reg_small R _ 30 (by norm_num) (by rw [hm30]; omega)
    obtain ⟨hks, hke⟩ := hkey _ hA1 _ hsm (by change (t.put 30 mid).mem 30 < L;omega)
    obtain ⟨hts, hte⟩ := hthr _ hA1
    have hke' : (key (reg 30)).eval (t.put 30 mid).mem = K mid := by
      rw [hke]
      show K ((t.put 30 mid).mem 30) = K mid
      rw [hm30]
    refine BRun.mono (BRun.seq (B1 := 2) (B2 := 0)
      (mid := fun v => LBInv s L T K v ∧ LBMu v < LBMu t) ?_ (fun v hv => BRun.skip hv))
      (by omega)
    by_cases hKT : K mid < T
    · refine BRun.mono (BRun.ifYes hks hts (by rw [hke', hte]; exact hKT) (B := 1) ?_) (by omega)
      have hsucc := succ_small R (t.put 30 mid).mem (by rw [hm30]; omega) (by omega)
      refine BRun.set hsucc ?_
      have hev : ((reg 30 + 1 : Expr)).eval (t.put 30 mid).mem = mid + 1 := by
        show (t.put 30 mid).mem 30 + 1 = mid + 1
        rw [hm30]
      rw [hev]
      have hv28 : ((t.put 30 mid).put 28 (mid + 1)).mem 28 = mid + 1 := by
        simp [NatState.put]
      have hv29 : ((t.put 30 mid).put 28 (mid + 1)).mem 29 = hi := by
        simp [NatState.put, Function.update_apply, h29]
      refine ⟨⟨mid + 1, hi, hv28, hv29, by omega, hhL, ?_, hhi, ?_⟩, ?_⟩
      · intro j hj
        exact lt_of_le_of_lt (hmono j mid (by omega) (by omega)) hKT
      · exact ⟨hfr.1, hfr.2.1, Agree.put hA1 ⟨by omega, by omega⟩ _⟩
      · show gapPot (((t.put 30 mid).put 28 (mid + 1)).mem 29 - ((t.put 30 mid).put 28 (mid + 1)).mem 28)
          < gapPot (t.mem 29 - t.mem 28)
        rw [hv28, hv29, h28, h29]
        exact gapPot_lt_of_half (by omega) (by omega)
    · refine BRun.mono (BRun.ifNo hks hts (by rw [hte, hke']; omega) (B := 1) ?_) (by omega)
      have hev : (reg 30 : Expr).eval (t.put 30 mid).mem = mid := hm30
      refine BRun.set hsm ?_
      rw [hev]
      have hv28 : ((t.put 30 mid).put 29 mid).mem 28 = lo := by
        simp [NatState.put, Function.update_apply, h28]
      have hv29 : ((t.put 30 mid).put 29 mid).mem 29 = mid := by
        simp [NatState.put]
      refine ⟨⟨lo, mid, hv28, hv29, by omega, by omega, hlo, ?_, ?_⟩, ?_⟩
      · intro j hj1 hj2
        have := hmono mid j hj1 hj2
        omega
      · exact ⟨hfr.1, hfr.2.1, Agree.put hA1 ⟨by omega, by omega⟩ _⟩
      · show gapPot (((t.put 30 mid).put 29 mid).mem 29 - ((t.put 30 mid).put 29 mid).mem 28)
          < gapPot (t.mem 29 - t.mem 28)
        rw [hv28, hv29, h28, h29]
        exact gapPot_lt_of_half (by omega) (by omega)
  have hsmall : ∀ t, LBInv s L T K t →
      (reg 28 : Expr).small R t.mem ∧ (reg 29 : Expr).small R t.mem := by
    intro t ⟨lo, hi, h28, h29, hlh, hhL, _⟩
    exact ⟨reg_small R _ 28 (by norm_num) (by omega), reg_small R _ 29 (by norm_num) (by omega)⟩
  have hok28 : (0 : Expr).small R s.mem := by
    show 0 < R
    omega
  unfold lowerBound
  refine BRun.mono (BRun.seq (B1 := 1) (B2 := 1 + (4 * k + 1 + 0))
    (mid := fun t => t = s.put 28 0) (BRun.set hok28 rfl) ?_) (by omega)
  intro u hu
  subst hu
  have hA1 : Agree s (s.put 28 0).mem := Agree.put hs0 ⟨by omega, by omega⟩ 0
  obtain ⟨hls, hlv⟩ := hlen _ hA1
  refine BRun.seq (B1 := 1) (B2 := 4 * k + 1 + 0) (mid := LBInv s L T K)
    (BRun.set hls ?_) ?_
  · rw [hlv]
    refine ⟨0, L, ?_, ?_, by omega, le_refl _, fun j hj => absurd hj (by omega),
      fun j h1 h2 => absurd h2 (by omega), rfl, rfl, ?_⟩
    · simp [NatState.put, Function.update_apply]
    · simp [NatState.put]
    · exact Agree.put hA1 ⟨by omega, by omega⟩ _
  · intro v hv
    have hμ : LBMu v ≤ k := by
      obtain ⟨lo, hi, h28, h29, hlh, hhL, _⟩ := hv
      unfold LBMu
      rw [h28, h29]
      exact gapPot_le_of_lt_pow (lt_of_le_of_lt (by omega) hk)
    have hloop := BRun.while_rule (R := R) (reg 28) (reg 29)
      (cmds [.set 30 ((reg 28 + reg 29) / 2),
        .ifLt (key (reg 30)) threshold (.set 28 (reg 30 + 1)) (.set 29 (reg 30))])
      (LBInv s L T K) LBMu 3 hsmall hbody k v hv hμ
    refine BRun.mono (BRun.seq (B1 := 4 * k + 1) (B2 := 0) (mid := fun t =>
        LBInv s L T K t ∧ (reg 29 : Expr).eval t.mem ≤ (reg 28 : Expr).eval t.mem)
      (BRun.mono hloop (by omega)) (fun w hw => BRun.skip ?_)) (by omega)
    obtain ⟨⟨lo, hi, h28, h29, hlh, hhL, hlo, hhi, hfr⟩, hle⟩ := hw
    have hle2 : w.mem 29 ≤ w.mem 28 := hle
    refine ⟨lo, by omega, h28, hlo, ?_, hfr⟩
    intro j hj1 hj2
    exact hhi j (by omega) hj2

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree
open Expr (reg)
def catID (pts : Points) (l b j : ℕ) := ((catalog pts l b)[j]?).getD 0
def catY (pts : Points) (l b j : ℕ) := (point pts (catID pts l b j)).2.1
def keyY (e : Expr) := table 1 0 0 (table 3 (reg 12) (reg 13) e)

theorem catY_mono (pts : Points) (l b i j : ℕ)
    (hij : i ≤ j) (hj : j < (catalog pts l b).length) :
    catY pts l b i ≤ catY pts l b j := by
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  have hp : (catalog pts l b).Pairwise (fun x y => (point pts x).2.1 ≤ (point pts y).2.1) := by
    let rel := fun x y => decide ((point pts x).2.1 ≤ (point pts y).2.1)
    have ht : ∀ x y z, rel x y → rel y z → rel x z := by
      simp only [rel,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have ha : ∀ x y, (rel x y || rel y x) = true := by
      simp only [rel,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    unfold catalog
    simpa [rel] using List.pairwise_mergeSort (le := rel) ht ha (((xOrder pts).drop (b * 2^l)).take (2^l))
  simp only [catY,catID,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (hlt.trans hj),Option.getD_some]
  exact List.pairwise_iff_getElem.mp hp i j (hlt.trans hj) hj hlt

theorem catalog_search (pts : Points) (l b R k : ℕ) (S : Set ℕ) (s : NatState)
    (layout : Layout s.mem pts S) (hl : l ≤ height pts.length) (hb : b * 2^l < pts.length)
    (big : 128 < R) (len : pts.length < R) (w : ∀ i < pts.length, (point pts i).2.1 < R)
    (h12 : s.mem 12 = l) (h13 : s.mem 13 = b) (h14 : s.mem 14 = (catalog pts l b).length)
    (h53 : s.mem 53 < R) (hlr : l < R) (hbr : b < R)
    (hk : (catalog pts l b).length < 2 ^ k) :
    BRun R (lowerBound (reg 14) (reg 53) keyY) s (4 * k + 3)
      (fun t => ∃ r, r ≤ (catalog pts l b).length ∧ t.mem 28 = r ∧
        (∀ j < r, catY pts l b j < s.mem 53) ∧
        (∀ j, r ≤ j → j < (catalog pts l b).length → s.mem 53 ≤ catY pts l b j) ∧ Frame s t) := by
  have hc : (catalog pts l b).length < R := by
    simp only [catalog,xOrder,List.length_mergeSort,List.length_take,List.length_drop,List.length_range]
    omega
  refine lowerBound_inrange R (by omega) _ _ _ _ _ _ _ _ hc hk ?_ ?_ ?_ (catY_mono pts l b)
  · intro m hm
    have h := (hm 14 (by omega)).trans h14
    exact ⟨⟨Or.inl (by decide),h ▸ hc⟩,h⟩
  · intro m hm
    have h := hm 53 (by omega)
    exact ⟨⟨Or.inl (by decide),h ▸ h53⟩,h⟩
  intro m hm e he he'
  let a := e.eval m
  let i := catID pts l b a
  have hi : (catalog pts l b)[a]? = some i := by
    simp only [i,catID,List.getElem?_eq_getElem (show a < _ from he'),Option.getD_some]
  have him := List.mem_iff_getElem?.mpr ⟨a,hi⟩
  rw [catalog,List.mem_mergeSort] at him
  have him' := List.mem_of_mem_drop (List.mem_of_mem_take him)
  rw [xOrder,List.mem_mergeSort,List.mem_range] at him'
  have hf (f x y z : ℕ) : m (addr f x y z) = s.mem (addr f x y z) := by
    apply hm; right; unfold addr; omega
  have h12' := (hm 12 (by omega)).trans h12
  have h13' := (hm 13 (by omega)).trans h13
  have eq : (address 3 (reg 12) (reg 13) e).eval m = addr 3 l b a := by
    change addr 3 (m 12) (m 13) a = _
    rw [h12',h13']
  have hi' := (hf 3 l b a).trans ((layout.2.2.2 l hl b hb).1 a i hi).1
  have hy := (hf 1 0 0 i).trans (layout.2.1 i him').2
  have eq' : (address 1 0 0 (table 3 (reg 12) (reg 13) e)).eval m = addr 1 0 0 i := by
    change addr 1 0 0 (m ((address 3 (reg 12) (reg 13) e).eval m)) = _
    rw [eq,hi']
  have hs : (table 3 (reg 12) (reg 13) e).small R m := by
    refine ⟨?_,?_,?_⟩
    · change 128 < R ∧ 3 < R ∧ (Outside 64 12 ∧ m 12 < R) ∧ (Outside 64 13 ∧ m 13 < R) ∧ _
      exact ⟨big,by omega,⟨Or.inl (by decide),by omega⟩,⟨Or.inl (by decide),by omega⟩,he⟩
    · rw [eq]; exact Or.inr (Nat.le_add_right _ _)
    · rw [eq,hi'];omega
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change 128 < R ∧ 1 < R ∧ 0 < R ∧ 0 < R ∧ _
    exact ⟨big,by omega,by omega,by omega,hs⟩
  · rw [eq']; exact Or.inr (Nat.le_add_right _ _)
  · rw [eq',hy]; exact w _ him'
  · change m ((address 1 0 0 (table 3 (reg 12) (reg 13) e)).eval m) = _
    rw [eq'];exact hy
end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree
open Expr (reg)

def rankID (pts : Points) (j : ℕ) := ((xOrder pts)[j]?).getD 0
def primaryX (pts : Points) (j : ℕ) := (point pts (rankID pts j)).1
def keyX (e : Expr) := table 0 0 0 (table 3 0 e 0)

theorem primaryX_mono (pts : Points) (i j : ℕ) (hij : i ≤ j) (hj : j < pts.length) :
    primaryX pts i ≤ primaryX pts j := by
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  have hp : (xOrder pts).Pairwise (fun x y => (point pts x).1 ≤ (point pts y).1) := by
    let rel := fun x y => decide ((point pts x).1 ≤ (point pts y).1)
    have ht : ∀ x y z, rel x y → rel y z → rel x z := by
      simp only [rel,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have ha : ∀ x y, (rel x y || rel y x) = true := by
      simp only [rel,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    unfold xOrder
    simpa [rel] using List.pairwise_mergeSort (le := rel) ht ha (List.range pts.length)
  have hj' : j < (xOrder pts).length := by simpa [xOrder] using hj
  simp only [primaryX,rankID,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem (hlt.trans hj'),Option.getD_some]
  exact List.pairwise_iff_getElem.mp hp i j (hlt.trans hj') hj' hlt

theorem primary_search (pts : Points) (R k : ℕ) (S : Set ℕ) (s : NatState)
    (layout : Layout s.mem pts S) (threshold : Expr) (T : ℕ)
    (hthr : ∀ m, Agree s m → threshold.small R m ∧ threshold.eval m = T)
    (big : 128 < R) (len : pts.length < R) (w : ∀ i < pts.length, (point pts i).1 < R)
    (hk : pts.length < 2 ^ k) :
    BRun R (lowerBound (reg 4) threshold keyX) s (4 * k + 3)
      (fun t => ∃ r, r ≤ pts.length ∧ t.mem 28 = r ∧
        (∀ j < r, primaryX pts j < T) ∧
        (∀ j, r ≤ j → j < pts.length → T ≤ primaryX pts j) ∧ Frame s t) := by
  refine lowerBound_inrange R (by omega) _ _ _ _ _ _ _ _ len hk ?_ hthr ?_ (primaryX_mono pts)
  · intro m hm
    have h := (hm 4 (by omega)).trans layout.1
    exact ⟨⟨Or.inl (by decide),h ▸ len⟩,h⟩
  intro m hm e he he'
  let a := e.eval m
  let i := rankID pts a
  have ha : a < (xOrder pts).length := by simpa [xOrder,a] using he'
  have hi : (xOrder pts)[a]? = some i := by
    simp only [i,rankID,List.getElem?_eq_getElem ha,Option.getD_some]
  have him := List.mem_iff_getElem?.mpr ⟨a,hi⟩
  rw [xOrder,List.mem_mergeSort,List.mem_range] at him
  have hcat : (catalog pts 0 a)[0]? = some i := by
    have hdrop : (xOrder pts).drop a = i :: (xOrder pts).drop (a+1) := by
      rw [List.drop_eq_getElem_cons ha]
      simp [List.getElem?_eq_getElem ha] at hi
      rw [hi]
    have ht : List.take 1 (i :: List.drop (a+1) (xOrder pts)) = [i] := rfl
    simp [catalog,hdrop,ht]
  have hf (f x y z : ℕ) : m (addr f x y z) = s.mem (addr f x y z) := by
    apply hm; right; unfold addr; omega
  have hi' := (hf 3 0 a 0).trans ((layout.2.2.2 0 (by omega) a (by simpa [a] using he')).1 0 i hcat).1
  have hx := (hf 0 0 0 i).trans (layout.2.1 i him).1
  have eq' : (address 0 0 0 (table 3 0 e 0)).eval m = addr 0 0 0 i := by
    change addr 0 0 0 (m (addr 3 0 a 0)) = _
    rw [hi']
  have hs : (table 3 0 e 0).small R m := by
    refine ⟨?_,?_,?_⟩
    · change 128 < R ∧ 3 < R ∧ 0 < R ∧ _ ∧ 0 < R
      exact ⟨big,by omega,by omega,he,by omega⟩
    · exact Or.inr (Nat.le_add_right _ _)
    · change m (addr 3 0 a 0) < R
      rw [hi'];omega
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change 128 < R ∧ 0 < R ∧ 0 < R ∧ 0 < R ∧ _
    exact ⟨big,by omega,by omega,by omega,hs⟩
  · rw [eq']; exact Or.inr (Nat.le_add_right _ _)
  · rw [eq',hx]; exact w _ him
  · change m ((address 0 0 0 (table 3 0 e 0)).eval m) = _
    rw [eq'];exact hx
end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree
open Expr (reg)

theorem agree_layout {s : NatState} {m : ℕ → ℕ} {pts : Points} {S : Set ℕ}
    (h : Layout s.mem pts S) (ha : Agree s m) : Layout m pts S := by
  have hf : ∀ f l b i, m (addr f l b i) = s.mem (addr f l b i) := by
    intro f l b i; apply ha; right; unfold addr; omega
  simpa only [Layout, hf, ha 4 (by omega)] using h

def primaryPair :=
  cmds [lowerBound (reg 4) (reg 51) keyX,.set 55 (reg 28),
        lowerBound (reg 4) (reg 52+1) keyX,.set 56 (reg 28)]

theorem paired_primary_search (pts : Points) (R k : ℕ) (S : Set ℕ) (s : NatState)
    (layout : Layout s.mem pts S) (big : 128 < R) (len : pts.length < R)
    (w : ∀ i < pts.length, (point pts i).1 < R)
    (h51 : s.mem 51 < R) (h52 : s.mem 52 < R) (hk : pts.length < 2 ^ k) :
    BRun R primaryPair s (8*k+8) (fun t =>
      t.mem 55 ≤ pts.length ∧ t.mem 56 ≤ pts.length ∧
      (∀ i < pts.length,
        (t.mem 55 ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < t.mem 56) ↔
          (s.mem 51 ≤ (point pts i).1 ∧ (point pts i).1 ≤ s.mem 52)) ∧
      Layout t.mem pts S ∧ t.input = s.input ∧ t.output = s.output ∧
      ∀ j, (j < 28 ∨ 31 ≤ j) → j ≠ 55 → j ≠ 56 → t.mem j = s.mem j) := by
  obtain ⟨m,u,hu,hm,lo,hlo,he,lt,ge,fr⟩ :=
    primary_search pts R k S s layout (reg 51) (s.mem 51)
      (fun _ h => ⟨⟨Or.inl (by decide),by rw [h 51 (by omega)];exact h51⟩,h 51 (by omega)⟩) big len w hk
  let v := u.put 55 lo
  have ev : BEval R (.set 55 (reg 28)) u 1 v := by
    unfold v;rw [← he];exact .set ⟨Or.inl (by decide),by omega⟩
  have vl : Layout v.mem pts S := by
    have hf : ∀ f l b i, v.mem (addr f l b i) = u.mem (addr f l b i) := by
      intro f l b i;exact Function.update_of_ne (by unfold addr;omega) _ _
    have h4 : v.mem 4 = u.mem 4 := by simp [v,NatState.put]
    simpa only [Layout,hf,h4] using agree_layout layout fr.2.2
  have e52 : v.mem 52 = s.mem 52 := by simp [v,NatState.put,fr.2.2 52 (by omega)]
  have thr : ∀ a, Agree v a → (reg 52+1 : Expr).small R a ∧ (reg 52+1 : Expr).eval a = s.mem 52+1 := by
    intro a ha
    have h := (ha 52 (by omega)).trans e52
    exact ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 1 < R;omega⟩,congrArg Nat.succ h⟩
  obtain ⟨n,z,hz,hn,hi,hhi,hz28,lt',ge',fz⟩ :=
    primary_search pts R k S v vl _ _ thr big len w hk
  let t := z.put 56 hi
  have et : BEval R (.set 56 (reg 28)) z 1 t := by
    unfold t;rw [← hz28];exact .set ⟨Or.inl (by decide),by omega⟩
  have e55 : t.mem 55 = lo := by simp [t,NatState.put,fz.2.2 55 (by omega),v]
  have e56 : t.mem 56 = hi := by simp [t,NatState.put]
  have hf : ∀ j, (j < 28 ∨ 31 ≤ j) → j ≠ 55 → j ≠ 56 → t.mem j = s.mem j := by
    intro j hj h5 h6
    simp [t,NatState.put,Function.update_of_ne h6,fz.2.2 j hj,v,Function.update_of_ne h5,fr.2.2 j hj]
  refine ⟨_,t,.seq hu (.seq ev (.seq hz (.seq et (.skip _)))),by omega,by omega,by omega,?_,?_,
    fz.1.trans fr.1,fz.2.1.trans fr.2.1,hf⟩
  · intro i h
    have hmem : i ∈ xOrder pts := by simp [xOrder,h]
    have hidx := List.idxOf_lt_length_of_mem hmem
    have hrank : (xOrder pts).idxOf i < pts.length := by simpa [xOrder] using hidx
    have hx : primaryX pts ((xOrder pts).idxOf i) = (point pts i).1 := by
      simp only [primaryX,rankID,List.getElem?_eq_getElem hidx,List.getElem_idxOf hidx,Option.getD_some]
    specialize lt ((xOrder pts).idxOf i)
    specialize lt' ((xOrder pts).idxOf i)
    specialize ge ((xOrder pts).idxOf i)
    specialize ge' ((xOrder pts).idxOf i)
    rw [hx] at lt lt' ge ge'
    omega
  · have haddr : ∀ f l b i, t.mem (addr f l b i) = s.mem (addr f l b i) := by
      intro f l b i; apply hf <;> unfold addr <;> omega
    simpa only [Layout,haddr,hf 4 (by omega) (by decide) (by decide)] using layout
end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree
open Classical
open DynApproxIdx.Main

theorem cover_count (fuel : ℕ) : ∀ (l lo hi r : ℕ), hi < 2 ^ fuel →
    (cover fuel l lo hi).countP (containsRank r) =
      if lo ≤ r / 2 ^ l ∧ r / 2 ^ l < hi then 1 else 0 := by
  induction fuel with
  | zero =>
    intro l lo hi r h
    have h0 : hi = 0 := by simpa using h
    subst h0
    simp [cover]
  | succ fuel ih =>
    intro l lo hi r h
    have hP : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    have h' : hi < 2 * 2 ^ fuel := by rw [← hP]; exact h
    have hhi : hi / 2 < 2 ^ fuel := by
      generalize 2 ^ fuel = P at h' ⊢
      omega
    have key := ih (l + 1) ((lo + 1) / 2) (hi / 2) r hhi
    have hdiv : r / 2 ^ (l + 1) = r / 2 ^ l / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv] at key
    by_cases hlt : lo < hi
    · have cA : (if lo % 2 = 1 then [(l, lo)] else ([] : List (ℕ × ℕ))).countP (containsRank r)
          = if lo % 2 = 1 ∧ r / 2 ^ l = lo then 1 else 0 := by
        by_cases h1 : lo % 2 = 1 <;> by_cases h2 : r / 2 ^ l = lo <;>
          simp [h1, h2, containsRank]
      have cB : (if hi % 2 = 1 then [(l, hi - 1)] else ([] : List (ℕ × ℕ))).countP (containsRank r)
          = if hi % 2 = 1 ∧ r / 2 ^ l = hi - 1 then 1 else 0 := by
        by_cases h1 : hi % 2 = 1 <;> by_cases h2 : r / 2 ^ l = hi - 1 <;>
          simp [h1, h2, containsRank]
      simp only [cover, hlt, ↓reduceIte]
      rw [List.countP_append, List.countP_append, cA, cB, key]
      generalize r / 2 ^ l = q at *
      split_ifs <;> omega
    · have hn : ¬ (lo ≤ r / 2 ^ l ∧ r / 2 ^ l < hi) := by omega
      simp [cover, hlt, hn]

theorem cover_length_le (fuel : ℕ) : ∀ (l lo hi : ℕ), (cover fuel l lo hi).length ≤ 2 * fuel := by
  induction fuel with
  | zero => intro l lo hi; simp [cover]
  | succ n ih =>
    intro l lo hi
    by_cases h : lo < hi
    · simp only [cover, h, ↓reduceIte, List.length_append]
      have h1 : (if lo % 2 = 1 then [(l, lo)] else ([] : List (ℕ × ℕ))).length ≤ 1 := by
        split_ifs <;> simp
      have h2 : (if hi % 2 = 1 then [(l, hi - 1)] else ([] : List (ℕ × ℕ))).length ≤ 1 := by
        split_ifs <;> simp
      have h3 := ih (l + 1) ((lo + 1) / 2) (hi / 2)
      omega
    · simp [cover, h]

theorem lt_two_pow_height_succ (n hi : ℕ) (h : hi ≤ n) : hi < 2 ^ (height n + 1) := by
  have h1 : max 1 n ≤ 2 ^ Nat.clog 2 (max 1 n) := Nat.le_pow_clog (by norm_num) _
  have h2 : n ≤ max 1 n := le_max_right _ _
  have h3 : 2 ^ Nat.clog 2 (max 1 n) < 2 ^ (Nat.clog 2 (max 1 n) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  unfold height
  omega

theorem cover_length_height (n lo hi : ℕ) :
    (cover (height n + 1) 0 lo hi).length ≤ 2 * (height n + 1) :=
  cover_length_le _ _ _ _

theorem catalogHits_cover (pts : Points) (S : Set ℕ) (a b c d lo hi fuel : ℕ)
    (hfuel : hi < 2 ^ fuel)
    (hrank : ∀ i < pts.length,
      (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
        (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b)) (i : ℕ) :
    catalogHits pts S (cover fuel 0 lo hi) c d i = if i ∈ inRect pts S a b c d then 1 else 0 := by
  classical
  by_cases hi' : i < pts.length
  · obtain ⟨p, hp⟩ : ∃ p, pts[i]? = some p := ⟨pts[i], List.getElem?_eq_getElem hi'⟩
    have hpt : point pts i = p := by simp [point, hp]
    have hr := hrank i hi'
    rw [hpt] at hr
    have hcount := cover_count fuel 0 lo hi ((xOrder pts).idxOf i) hfuel
    simp only [pow_zero, Nat.div_one] at hcount
    have hmem : i ∈ inRect pts S a b c d ↔
        (i ∈ S ∧ a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2.1 ∧ p.2.1 ≤ d) := by
      constructor
      · rintro ⟨hs, v, hv, hr'⟩
        rw [hp] at hv
        cases hv
        exact ⟨hs, hr'⟩
      · rintro ⟨hs, hr'⟩
        exact ⟨hs, p, hp, hr'⟩
    unfold catalogHits
    by_cases hS : i ∈ S
    · by_cases hy : c ≤ p.2.1 ∧ p.2.1 ≤ d
      · rw [hpt]
        have hc : i < pts.length ∧ i ∈ S ∧ c ≤ p.2.1 ∧ p.2.1 ≤ d := ⟨hi', hS, hy⟩
        rw [if_pos hc, hcount]
        by_cases hx : a ≤ p.1 ∧ p.1 ≤ b
        · rw [if_pos (hr.mpr hx), if_pos]
          rw [hmem]; exact ⟨hS, hx.1, hx.2, hy.1, hy.2⟩
        · rw [if_neg (fun h => hx (hr.mp h)), if_neg]
          rw [hmem]; rintro ⟨_, h1, h2, _, _⟩; exact hx ⟨h1, h2⟩
      · rw [hpt, if_neg (by tauto), if_neg]
        rw [hmem]; rintro ⟨_, _, _, h1, h2⟩; exact hy ⟨h1, h2⟩
    · rw [hpt, if_neg (by tauto), if_neg]
      rw [hmem]; rintro ⟨h, _⟩; exact hS h
  · have h0 : ¬ (i ∈ inRect pts S a b c d) := by
      rintro ⟨_, q, hq, _⟩
      have : pts[i]? = none := List.getElem?_eq_none (by omega)
      rw [this] at hq; cases hq
    unfold catalogHits
    rw [if_neg (by tauto), if_neg h0]

theorem report_exact (pts : Points) (S : Set ℕ) (a b c d lo hi fuel : ℕ) (out : List ℕ)
    (hfuel : hi < 2 ^ fuel)
    (hrank : ∀ i < pts.length,
      (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
        (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b))
    (hout : ∀ i, out.count i = catalogHits pts S (cover fuel 0 lo hi) c d i) :
    out.Nodup ∧ ∀ i, i ∈ out ↔ i ∈ inRect pts S a b c d := by
  classical
  have hc : ∀ i, out.count i = if i ∈ inRect pts S a b c d then 1 else 0 := by
    intro i; rw [hout, catalogHits_cover pts S a b c d lo hi fuel hfuel hrank]
  refine ⟨List.nodup_iff_count_le_one.mpr ?_, ?_⟩
  · intro i; rw [hc]; split_ifs <;> omega
  · intro i
    rw [← List.count_pos_iff, hc]
    split_ifs with h <;> simp [h]

theorem hits_pos_iff (pts : Points) (S : Set ℕ) (a b c d lo hi fuel : ℕ)
    (hfuel : hi < 2 ^ fuel)
    (hrank : ∀ i < pts.length,
      (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
        (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b)) :
    (∃ i, 0 < catalogHits pts S (cover fuel 0 lo hi) c d i) ↔
      (inRect pts S a b c d).Nonempty := by
  classical
  constructor
  · rintro ⟨i, hi'⟩
    rw [catalogHits_cover pts S a b c d lo hi fuel hfuel hrank] at hi'
    refine ⟨i, ?_⟩
    by_contra h
    rw [if_neg h] at hi'
    omega
  · rintro ⟨i, hi'⟩
    refine ⟨i, ?_⟩
    rw [catalogHits_cover pts S a b c d lo hi fuel hfuel hrank, if_pos hi']
    exact Nat.one_pos

theorem witness_sound (pts : Points) (S : Set ℕ) (a b c d lo hi fuel : ℕ) (w : ℕ)
    (hfuel : hi < 2 ^ fuel)
    (hrank : ∀ i < pts.length,
      (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
        (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b))
    (hw : 0 < catalogHits pts S (cover fuel 0 lo hi) c d w) :
    w ∈ inRect pts S a b c d := by
  classical
  rw [catalogHits_cover pts S a b c d lo hi fuel hfuel hrank] at hw
  by_contra h
  rw [if_neg h] at hw
  omega

end DynApproxIdx.Main.RangeTree

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree

theorem reportTrace_fact83 (h : ReportTrace) :
    ∃ Q : ℕ, ∀ (pts : Points) (S : Set ℕ) (a b c d σ : ℕ) (s : NatState),
      S ⊆ {j | j < pts.length} → BoundedWords (pointWords pts) σ →
      BoundedWords (RROp.report a b c d).words σ → s.input = [a, b, c, d] →
      Layout s.mem pts S →
      ∃ n t, BEval (cap σ) reportCmd s n t ∧ t.input = [] ∧ Layout t.mem pts S ∧
        (t.output.drop s.output.length).Nodup ∧
        (∀ i, i ∈ t.output.drop s.output.length ↔ i ∈ inRect pts S a b c d) ∧
        n ≤ Q * ((H pts.length) ^ 2 + (t.output.drop s.output.length).length) := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨3 * Q, ?_⟩
  intro pts S a b c d σ s hS hp hw hin hlay
  obtain ⟨n, t, lo, hi, hev, hin', hlay', hhi, hrank, hcount, hn⟩ :=
    hQ pts S a b c d σ s hS hp hw hin hlay
  have hfuel : hi < 2 ^ H pts.length := lt_two_pow_height_succ pts.length hi hhi
  obtain ⟨hnd, hmem⟩ := report_exact pts S a b c d lo hi (H pts.length)
    (t.output.drop s.output.length) hfuel hrank hcount
  refine ⟨n, t, hev, hin', hlay', hnd, hmem, ?_⟩
  have hnl : (cover (H pts.length) 0 lo hi).length ≤ 2 * H pts.length :=
    cover_length_le _ _ _ _
  have hH : 1 ≤ H pts.length := by unfold H; omega
  have h1 : ((cover (H pts.length) 0 lo hi).length + 1) * H pts.length ≤ 3 * (H pts.length) ^ 2 := by
    nlinarith
  have h2 : n ≤ Q * (3 * (H pts.length) ^ 2 + (t.output.drop s.output.length).length) :=
    le_trans hn (Nat.mul_le_mul_left _ (by omega))
  have h3 : Q * (3 * (H pts.length) ^ 2 + (t.output.drop s.output.length).length) ≤
      3 * Q * ((H pts.length) ^ 2 + (t.output.drop s.output.length).length) := by
    nlinarith [Nat.zero_le (Q * (t.output.drop s.output.length).length)]
  exact le_trans h2 h3

end DynApproxIdx.Main.RangeTree.RAM

set_option autoImplicit false
namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {pts : Points} {S : Set ℕ} {σ l b R x y i j d : ℕ} {s t : NatState}

def Stable (s t : NatState) : Prop := t.input=s.input ∧ ∀ a, a<45 ∨ 46< a → t.mem a=s.mem a
theorem Stable.refl (s : NatState) : Stable s s := ⟨rfl,fun _ _ => rfl⟩
theorem Stable.trans {u : NatState} (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.1.trans h.1,fun a ha => (g.2 a ha).trans (h.2 a ha)⟩
theorem Stable.put (s : NatState) (i v : ℕ) (lo : 45≤ i) (hi : i≤46) : Stable s (s.put i v) :=
  ⟨rfl,fun _ _=>Function.update_of_ne (by omega) _ _⟩
theorem Stable.layout (h : Stable s t) (hs : Layout s.mem pts S) : Layout t.mem pts S := by
  have hf : ∀ f l b i, t.mem (addr f l b i) = s.mem (addr f l b i) :=
    fun _ _ _ _=>h.2 _ (.inr (by unfold addr;omega))
  simpa only [Layout,hf,h.2 4 (by decide)] using hs

theorem coord_bound (hw : BoundedWords (pointWords pts) σ) (hi : i < pts.length) :
    (point pts i).1 < cap σ ∧ (point pts i).2.1 < cap σ := by
  have hp : point pts i ∈ pts := by
    simp only [point,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  have bound : σ+3≤ cap σ := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0< σ+3) (by decide : 1≤8)
  constructor
  · have := hw (point pts i).1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hp,by simp⟩));omega
  · have := hw (point pts i).2.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hp,by simp⟩));omega

theorem small_table {m : ℕ→ℕ} {f a c e : Expr} (bg : 128< R)
    (hf : f.small R m) (ha : a.small R m) (hc : c.small R m) (he : e.small R m)
    (hv : (table f a c e).eval m < R) : (table f a c e).small R m :=
  ⟨⟨bg,hf,ha,hc,he⟩,.inr (Nat.le_add_right _ _),hv⟩

theorem id_bound (h : i∈catalog pts l b) : i< pts.length := by
  unfold catalog at h
  rw [List.mem_mergeSort] at h
  simpa [xOrder] using List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem ys_sorted (pts : Points) (l b : ℕ) :
    (catalog pts l b).Pairwise (fun x y => (point pts x).2.1 ≤ (point pts y).2.1) := by
  let rel := fun x y => decide ((point pts x).2.1 ≤ (point pts y).2.1)
  have ht : ∀ x y z, rel x y → rel y z → rel x z := by
    simp only [rel,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have ha : ∀ x y, (rel x y || rel y x) = true := by
    simp only [rel,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  unfold catalog
  simpa [rel] using List.pairwise_mergeSort (le := rel) ht ha (((xOrder pts).drop (b * 2^l)).take (2^l))

def threadVal := table 5 (reg 12) (reg 13) (table 4 (reg 12) (reg 13) (reg 46))
def testY := table 1 0 0 (reg 46)
def stream := Cmd.whileLt 0 (reg 45) (cmds [
  .set 46 (reg 45-1),.ifLt (reg 54) testY (.set 45 0)
    (cmds [.write (reg 46), .set 45 threadVal])])
def Results (pts : Points) (S : Set ℕ) (d : ℕ) (xs out : List ℕ) :=
  ∀ i, out.count i=if i∈xs ∧ i∈S ∧ (point pts i).2.1≤ d then 1 else 0

theorem stream_end (bg : 128< R) (z : s.mem 45=0) : BEval R stream s 1 s :=
  .stop ⟨by change 0< R;omega,.inl (by decide),by omega⟩ (by change s.mem 45≤0;omega)

theorem thread_val (hw : BoundedWords (pointWords pts) σ)
    (hl : l≤ height pts.length) (hb : b*2^l< pts.length)
    (lay : Layout s.mem pts S) (h12 : s.mem 12=l) (h13 : s.mem 13=b) (h46 : s.mem 46=i)
    (atI : (catalog pts l b)[j]?=some i) (live : i∈S) :
    threadVal.small (cap σ) s.mem ∧ threadVal.eval s.mem=nextLive (catalog pts l b) S j := by
  have cat := lay.2.2.2 l hl b hb
  obtain ⟨_,slot,nxt⟩ := cat.1 _ _ atI
  have hi := id_bound (List.mem_iff_getElem?.mpr ⟨j,atI⟩)
  have sz := Delete.length_lt_cap hw
  have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
  have tl : height pts.length≤ pts.length := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_two_pow_self (n:=pts.length);omega
  have br := Nat.le_mul_of_pos_right b (Nat.two_pow_pos l)
  have jlt := (List.getElem?_eq_some_iff.mp atI).choose.trans (catalog_fits pts l b σ hw)
  have sr : (reg 12).small (cap σ) s.mem := ⟨.inl (by decide),by omega⟩
  have sb : (reg 13).small (cap σ) s.mem := ⟨.inl (by decide),by omega⟩
  have get : (table 4 (reg 12) (reg 13) (reg 46)).eval s.mem=j := by
    change s.mem (addr 4 (s.mem 12) (s.mem 13) (s.mem 46))=_
    rw [h12,h13,h46,slot]
  have get' : threadVal.eval s.mem=nextLive (catalog pts l b) S j := by
    change s.mem (addr 5 (s.mem 12) (s.mem 13) ((table 4 (reg 12) (reg 13) (reg 46)).eval s.mem))=_
    rw [get,h12,h13,nxt live]
  refine ⟨small_table bg (by change 5< cap σ;omega) sr sb
    (small_table bg (by change 4< cap σ;omega) sr sb ⟨.inl (by decide),by omega⟩ (get.trans_lt jlt))
      (get'.trans_lt ((Delete.next_bound pts l b j S).trans_lt (by omega))),get'⟩
end DynApproxIdx.Main.RangeTree.RAM.Report

namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2800000
variable {pts : Points} {S : Set ℕ} {σ l b R x y i j d : ℕ} {s t : NatState}

theorem stream_run (hw : BoundedWords (pointWords pts) σ)
    (hl : l≤ height pts.length) (hb : b*2^l< pts.length) (hd : d< cap σ)
    (xs : List ℕ) (drop : (catalog pts l b).drop j=xs)
    (lay : Layout s.mem pts S) (h12 : s.mem 12=l) (h13 : s.mem 13=b) (h54 : s.mem 54=d)
    (first : s.mem 45=fst S xs) :
    ∃ m t out, BEval (cap σ) stream s m t ∧ m≤5*out.length+5 ∧ Stable s t ∧
      t.output=s.output++out ∧ Results pts S d xs out := by
  have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
  induction xs generalizing j s with
  | nil =>
    have z : s.mem 45=0 := first
    exact ⟨_,_,[],stream_end bg z,by simp,.refl _,by simp,by simp [Results]⟩
  | cons x xs ih =>
    have atX : (catalog pts l b)[j]?=some x := by
      have e : ((catalog pts l b).drop j)[0]?=some x := by rw [drop];rfl
      simpa [List.getElem?_drop] using e
    have tail : (catalog pts l b).drop (j+1)=xs := by
      rw [←List.drop_drop,drop];rfl
    by_cases live : x∈S
    · have fstx : s.mem 45=x+1 := by simpa [fst,live] using first
      have hi := id_bound (List.mem_iff_getElem?.mpr ⟨j,atX⟩)
      have sz := Delete.length_lt_cap hw
      have valid := (coord_bound hw hi).2
      have chk : (0 : Expr).small (cap σ) s.mem ∧ (reg 45).small (cap σ) s.mem :=
        ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩
      have pos : (0 : Expr).eval s.mem < (reg 45).eval s.mem := by change 0< s.mem 45;omega
      let u := s.put 46 x
      have fu : Stable s u := Stable.put _ _ _ (by decide) (by decide)
      have ul := fu.layout lay
      have u46 : u.mem 46=x := by simp [u,NatState.put]
      have u54 : u.mem 54=d := (fu.2 _ (by decide)).trans h54
      have eu : BEval (cap σ) (.set 46 (reg 45-1)) s 1 u := by
        have e : (reg 45-1 : Expr).eval s.mem=x := by change s.mem 45-1=x;omega
        unfold u;rw [←e]
        exact .set ⟨⟨.inl (by decide),by omega⟩,by change 1< cap σ;omega⟩
      have y : testY.eval u.mem=(point pts x).2.1 := by
        change u.mem (addr 1 0 0 (u.mem 46))=_
        rw [u46,(ul.2.1 x hi).2]
      have good : (reg 54).small (cap σ) u.mem ∧ testY.small (cap σ) u.mem := by
        refine ⟨⟨.inl (by decide),by omega⟩,?_⟩
        unfold testY
        apply small_table bg
        · change 1< cap σ;omega
        · change 0< cap σ;omega
        · change 0< cap σ;omega
        · exact ⟨.inl (by decide),by omega⟩
        · exact y.trans_lt valid
      by_cases upper : d<(point pts x).2.1
      · let v := u.put 45 0
        have ev : BEval (cap σ) (.set 45 0) u 1 v := .set (by change 0< cap σ;omega)
        have stop := stream_end (s:=v) bg (by simp [v,NatState.put])
        refine ⟨_,_,[],.more chk pos (.seq eu (.seq (.yes good (by change u.mem 54< testY.eval u.mem;omega) ev)
          (.skip _))) stop,by decide,fu.trans (Stable.put _ _ _ (by decide) (by decide)),by simp [v,u,NatState.put],?_⟩
        have sorted := (ys_sorted pts l b).sublist (List.drop_sublist j _)
        rw [drop,List.pairwise_cons] at sorted
        intro i
        rw [if_neg]
        · simp
        · rintro ⟨mem,_,le⟩
          rcases List.mem_cons.mp mem with rfl|mem
          · omega
          · have := sorted.1 i mem;omega
      · let v := {u with output:=u.output++[x]}
        have ev : BEval (cap σ) (.write (reg 46)) u 1 v := by
          have e : (reg 46).eval u.mem=x := u46
          unfold v;rw [←e]
          exact .write ⟨.inl (by decide),by omega⟩
        let z := v.put 45 (nextLive (catalog pts l b) S j)
        have fv : Stable s v := fu
        have fz : Stable s z := fv.trans (Stable.put _ _ _ (by decide) (by decide))
        obtain ⟨sm,val⟩ := thread_val hw hl hb (fv.layout lay) ((fv.2 _ (by decide)).trans h12)
          ((fv.2 _ (by decide)).trans h13) (show v.mem 46=x from u46) atX live
        have ez : BEval (cap σ) (.set 45 threadVal) v 1 z := by unfold z;rw [←val];exact .set sm
        have next : z.mem 45=fst S xs := by simp [z,NatState.put,nextLive_eq_fst,tail]
        obtain ⟨m,t,out,et,mb,ft,ot,res⟩ := ih tail (fz.layout lay) ((fz.2 _ (by decide)).trans h12)
          ((fz.2 _ (by decide)).trans h13) ((fz.2 _ (by decide)).trans h54) next
        refine ⟨_,_,x::out,.more chk pos (.seq eu (.seq (.no good (by change testY.eval u.mem≤ u.mem 54;omega)
          (.seq ev (.seq ez (.skip _)))) (.skip _))) et,?_,fz.trans ft,?_,?_⟩
        · simp only [List.length_cons];omega
        · rw [ot];change (s.output++[x])++out=_
          simp
        · have nd := (catalog_nodup pts l b).sublist (List.drop_sublist j _)
          rw [drop,List.nodup_cons] at nd
          intro i
          by_cases eq : i=x
          · subst i;simp [res x,nd.1,live,le_of_not_gt upper]
          · simp [res i,eq,Ne.symm eq]
    · have f : s.mem 45=fst S xs := by simpa [fst,live] using first
      obtain ⟨m,t,out,et,mb,ft,ot,res⟩ := ih tail lay h12 h13 h54 f
      refine ⟨m,t,out,et,mb,ft,ot,?_⟩
      intro i
      by_cases eq : i=x
      · subst i;simp [res x,live]
      · simp [res i,eq]
end DynApproxIdx.Main.RangeTree.RAM.Report
namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {pts : Points} {S : Set ℕ} {σ l b R x y i j d : ℕ} {s t : NatState}
variable {pts : Points} {S : Set ℕ} {l b r p c d σ : ℕ} {s : NatState}
theorem hits_seek (ids : List ℕ) (nd : ids.Nodup)
    (hn : ids.length≤2^l) (hr : r≤ ids.length)
    (ret : p=Seek.callAns true (SlotLive ids S) ids.length l r) :
    (p=ids.length ∧ ∀ i∈ids.drop r,i∉S) ∨
    (p< ids.length ∧ ∃ i, ids[p]?=some i ∧ fst S (ids.drop r)=i+1) := by
  by_cases lt : r< ids.length
  · rw [Seek.callAns,if_pos lt] at ret
    change p=(seekFwd (SlotLive ids S) ids.length l r).getD ids.length at ret
    obtain ⟨hit,miss⟩ := seekFwd_correct (SlotLive ids S) ids.length l r lt hn
    cases eq : seekFwd (SlotLive ids S) ids.length l r with
    | none =>
      rw [eq,Option.getD_none] at ret
      refine .inl ⟨ret,?_⟩
      intro i hi live
      obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hi
      rw [List.getElem?_drop] at hq
      exact miss eq _ (by omega) (List.getElem?_eq_some_iff.mp hq).choose ⟨i,hq,live⟩
    | some j =>
      rw [eq,Option.getD_some] at ret
      subst p
      obtain ⟨rj,jl,⟨i,hi,live⟩,gap⟩ := hit j eq
      have at' : (ids.drop r)[j-r]?=some i := by rw [List.getElem?_drop,Nat.add_sub_of_le rj,hi]
      refine .inr ⟨jl,i,hi,(first_at live _ (nd.sublist (List.drop_sublist _ _)) _ at').mpr ?_⟩
      intro q hq x hx lx
      rw [List.getElem?_drop] at hx
      exact gap (r+q) (by omega) (by omega) (by omega) ⟨x,hx,lx⟩
  · rw [Seek.callAns,if_neg lt] at ret
    exact .inl ⟨ret,by rw [show r=ids.length by omega];simp⟩

theorem mem_suffix (before : ∀ j< r, catY pts l b j< c)
    (after : ∀ j, r≤ j → j<(catalog pts l b).length → c≤ catY pts l b j)
    (i : ℕ) : i∈(catalog pts l b).drop r ↔ i∈catalog pts l b ∧ c≤(point pts i).2.1 := by
  constructor
  · intro mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_drop] at hj
    have ge := after (r+j) (by omega) (List.getElem?_eq_some_iff.mp hj).choose
    exact ⟨List.mem_of_mem_drop mem,by simpa [catY,catID,hj] using ge⟩
  · rintro ⟨mem,ge⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have le : r≤ j := by
      by_contra! lt
      have y := before j lt
      simp [catY,catID,hj] at y;omega
    exact List.mem_iff_getElem?.mpr ⟨j-r,by rw [List.getElem?_drop,Nat.add_sub_of_le le,hj]⟩

theorem results_counts (before : ∀ j< r, catY pts l b j< c)
    (after : ∀ j, r≤ j → j<(catalog pts l b).length → c≤ catY pts l b j)
    {out : List ℕ} (res : Results pts S d ((catalog pts l b).drop r) out) :
    ∀ i, out.count i=catalogHits pts S [(l,b)] c d i := by
  intro i
  rw [res i];simp only [mem_suffix before after]
  unfold catalogHits
  by_cases hi : i< pts.length
  · simp only [Delete.catalog_member pts l b i hi]
    simp only [containsRank,List.countP_cons,List.countP_nil]
    split_ifs <;> simp_all only [decide_eq_true_eq] <;> first | rfl | tauto
  · have no : i∉catalog pts l b := fun e => hi (id_bound e)
    simp [hi,no]

def start := Cmd.ifLt (reg 27) (reg 14) (cmds [
  .set 45 (table 3 (reg 12) (reg 13) (reg 27)+1),stream]) .skip

theorem start_run (hw : BoundedWords (pointWords pts) σ)
    (hl : l≤ height pts.length) (hb : b*2^l< pts.length) (hd : d< cap σ)
    (lay : Layout s.mem pts S) (h12 : s.mem 12=l) (h13 : s.mem 13=b) (h54 : s.mem 54=d)
    (h14 : s.mem 14=(catalog pts l b).length)
    (hr : r≤(catalog pts l b).length)
    (ret : s.mem 27=Seek.callAns true (SlotLive (catalog pts l b) S) (catalog pts l b).length l r) :
    ∃ m t out, BEval (cap σ) start s m t ∧ m≤5*out.length+7 ∧ Stable s t ∧
      t.output=s.output++out ∧ Results pts S d ((catalog pts l b).drop r) out := by
  have cat := lay.2.2.2 l hl b hb
  have tr := Seek.tree_of_catalog pts S l b σ s hw hl hb h12 h13 h14 cat
  have bg := tr.big;have tl := tr.tall;have bl := tr.block
  have nr := catalog_fits pts l b σ hw
  have len : (catalog pts l b).length ≤ 2^l := by rw [Delete.len_catalog];exact min_le_left _ _
  rcases hits_seek _ (catalog_nodup pts l b) len hr ret with ⟨eq,no⟩|⟨lt,i,hi,hf⟩
  · refine ⟨_,_,[],.no ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 14≤ s.mem 27;omega) (.skip _),by decide,.refl _,by simp,?_⟩
    intro i
    rw [if_neg (fun e=>no i e.1 e.2.1)];simp
  · have small := Delete.length_lt_cap hw
    have il := id_bound (List.mem_iff_getElem?.mpr ⟨_,hi⟩)
    have get : (table 3 (reg 12) (reg 13) (reg 27)).eval s.mem=i := by
      change s.mem (addr 3 (s.mem 12) (s.mem 13) (s.mem 27))=_
      rw [h12,h13,(cat.1 _ _ hi).1]
    let u := s.put 45 (i+1)
    have eu : BEval (cap σ) (.set 45 (table 3 (reg 12) (reg 13) (reg 27)+1)) s 1 u := by
      have e : (table 3 (reg 12) (reg 13) (reg 27)+1 : Expr).eval s.mem=i+1 := by
        change (table 3 (reg 12) (reg 13) (reg 27)).eval s.mem+1=_;rw [get]
      unfold u;rw [←e]
      apply Executes.set
      refine ⟨?_,by change 1< cap σ;omega⟩
      apply small_table bg
      · change 3< cap σ;omega
      · exact ⟨.inl (by decide),by omega⟩
      · exact ⟨.inl (by decide),bl⟩
      · exact ⟨.inl (by decide),by omega⟩
      · exact get.trans_lt (by omega)
    have fu : Stable s u := Stable.put _ _ _ (by decide) (by decide)
    obtain ⟨m,t,out,et,mb,ft,ot,res⟩ := stream_run hw hl hb hd _ (j:=r) rfl (fu.layout lay)
      ((fu.2 _ (by decide)).trans h12) ((fu.2 _ (by decide)).trans h13) ((fu.2 _ (by decide)).trans h54)
      (by simp [u,NatState.put,hf])
    refine ⟨_,_,out,.yes ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 27< s.mem 14;omega) (.seq eu (.seq et (.skip _))),by omega,fu.trans ft,ot,res⟩
end DynApproxIdx.Main.RangeTree.RAM.Report
namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {pts : Points} {S : Set ℕ} {l b r p c d σ : ℕ} {s t : NatState}

def NodeFrame (s t : NatState) := t.input=s.input ∧ ∀ a, a<13 ∨ 46< a → t.mem a=s.mem a
theorem NodeFrame.trans {u : NatState} (h : NodeFrame s t) (g : NodeFrame t u) : NodeFrame s u :=
  ⟨g.1.trans h.1,fun a ha => (g.2 a ha).trans (h.2 a ha)⟩
theorem NodeFrame.layout (h : NodeFrame s t) (hs : Layout s.mem pts S) : Layout t.mem pts S := by
  have hf : ∀ f l b i, t.mem (addr f l b i) = s.mem (addr f l b i) :=
    fun _ _ _ _=>h.2 _ (.inr (by unfold addr;omega))
  simpa only [Layout,hf,h.2 4 (by decide)] using hs

def Batch (pts : Points) (S : Set ℕ) (c d : ℕ) (nodes : List (ℕ×ℕ)) (out : List ℕ) :=
  ∀ i, out.count i=catalogHits pts S nodes c d i
theorem Batch.nil (pts : Points) (S : Set ℕ) (c d : ℕ) : Batch pts S c d [] [] := by
  intro i;simp [catalogHits]
theorem Batch.append {xs ys : List (ℕ×ℕ)} {a b : List ℕ} (h : Batch pts S c d xs a)
    (g : Batch pts S c d ys b) : Batch pts S c d (xs++ys) (a++b) := by
  intro i;rw [List.count_append,h i,g i];unfold catalogHits
  rw [List.countP_append];split <;> simp

theorem node_run (hw : BoundedWords (pointWords pts) σ)
    (hl : l≤ height pts.length) (hb : b*2^l< pts.length)
    (hc : c< cap σ) (hd : d< cap σ)
    (lay : Layout s.mem pts S) (h8 : s.mem 8=2^l) (h12 : s.mem 12=l) (h13 : s.mem 13=b)
    (h53 : s.mem 53=c) (h54 : s.mem 54=d) :
    ∃ m t out, BEval (cap σ) reportNode s m t ∧ m≤32*H pts.length+5*out.length ∧
      NodeFrame s t ∧ t.output=s.output++out ∧ Batch pts S c d [(l,b)] out := by
  let ids := catalog pts l b
  let u := s.put 14 ids.length
  have fu : NodeFrame s u := ⟨rfl,fun a ha => Function.update_of_ne (by omega) _ _⟩
  have u12 := (fu.2 12 (by decide)).trans h12
  have u13 : u.mem 13=b := by simp [u,NatState.put,h13]
  have u14 : u.mem 14=ids.length := by simp [u,NatState.put]
  have u53 := (fu.2 53 (by decide)).trans h53
  have ul := fu.layout lay
  have tr := Seek.tree_of_catalog pts S l b σ u hw hl hb u12 u13 u14 (ul.2.2.2 l hl b hb)
  have bg := tr.big;have tl:=tr.tall;have pw:=tr.wide;have bl:=tr.block
  have pn := Delete.length_lt_cap hw;have h4:=lay.1
  have eu : BEval (cap σ) (.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8))) s 1 u := by
    have eq : (Expr.bin .min (reg 8) (reg 4-reg 13*reg 8)).eval s.mem=ids.length := by
      change min (s.mem 8) (s.mem 4-s.mem 13*s.mem 8)=(catalog pts l b).length
      rw [h8,h4,h13,Delete.len_catalog]
    unfold u;rw [←eq]
    exact .set ⟨⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,
        ⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have len : ids.length<2^(H pts.length) :=
    lt_two_pow_height_succ _ _ (by simp [ids,catalog,xOrder])
  obtain ⟨m,v,ev,mb,r,rl,v28,before,after,vi,vo,vf⟩ :=
    catalog_search pts l b (cap σ) _ S u ul hl hb bg (by omega) (fun i hi => (coord_bound hw hi).2)
      u12 u13 u14 (by omega) tl (by omega) len
  have fv : NodeFrame s v := fu.trans ⟨vi,fun a ha => vf a (by omega)⟩
  have vl := fv.layout lay
  have v12 := (fv.2 12 (by decide)).trans h12
  have v13 := (vf 13 (by decide)).trans u13
  have v14 := (vf 14 (by decide)).trans u14
  obtain ⟨n,w,ew,nb,ret,wi,wo,wf⟩ := Seek.report_call_trace pts S l b σ v hw hl hb v12 v13 v14
    (vl.2.2.2 l hl b hb) (v28.trans_le rl)
  have eq (a : ℕ) (ha : a<26 ∨ 41< a) : w.mem a=v.mem a := by
    rw [wf a (by omega) (by omega)];exact Function.update_of_ne (by omega) _ _
  have fw : NodeFrame s w := fv.trans ⟨wi,fun a ha => eq a (by omega)⟩
  rw [v28] at ret
  obtain ⟨k,z,out,ez,kb,fz,oz,res⟩ := start_run hw hl hb hd (fw.layout lay)
    ((eq _ (by decide)).trans v12) ((eq _ (by decide)).trans v13) ((fw.2 _ (by decide)).trans h54)
    ((eq _ (by decide)).trans v14) rl ret
  rw [u53] at before after
  cases ew with
  | seq init seek =>
    refine ⟨_,_,out,.seq eu (.seq ev (.seq init (.seq seek (.seq ez (.skip _))))),?_,
      fw.trans ⟨fz.1,fun a ha => fz.2 a (by omega)⟩,?_,results_counts before after res⟩
    · unfold H at *;omega
    · exact oz.trans (congrArg (fun ys=>ys++out) (wo.trans vo))
end DynApproxIdx.Main.RangeTree.RAM.Report

namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
variable {pts : Points} {S : Set ℕ} {l b r p c d σ : ℕ} {s t : NatState}

def choose (r : ℕ) (e : Expr) := Cmd.ifLt 0 (reg r%2) (cmds [.set 13 e,reportNode]) .skip
def walk := Cmd.whileLt (reg 55) (reg 56)
    (cmds [choose 55 (reg 55),choose 56 (reg 56-1),.set 55 ((reg 55+1)/2),
      .set 56 (reg 56/2),incr 12,.set 8 (2*reg 8)])

theorem choose_run (hw : BoundedWords (pointWords pts) σ) (hl : l≤ height pts.length)
    (hb : b*2^l< pts.length) (hc : c< cap σ) (hd : d< cap σ)
    (lay : Layout s.mem pts S) (h8 : s.mem 8=2^l) (h12 : s.mem 12=l)
    (h53 : s.mem 53=c) (h54 : s.mem 54=d)
    (e : Expr) (hr : r<64) (sr : s.mem r=p) (pr : p< cap σ)
    (sm : e.small (cap σ) s.mem) (val : e.eval s.mem=b) :
    ∃ m t out, BEval (cap σ) (choose r e) s m t ∧ m≤2+32*H pts.length+5*out.length ∧
      NodeFrame s t ∧ t.output=s.output++out ∧ Batch pts S c d (if p%2=1 then [(l,b)] else []) out := by
  have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
  have ok : (0:Expr).small (cap σ) s.mem ∧ (reg r%2 : Expr).small (cap σ) s.mem :=
    ⟨by change 0< cap σ;omega,⟨.inl hr,by omega⟩,by change 2< cap σ;omega⟩
  by_cases odd : p%2=1
  · rw [if_pos odd]
    let u := s.put 13 b
    have eu : BEval (cap σ) (.set 13 e) s 1 u := by unfold u;rw [←val];exact .set sm
    have fu : NodeFrame s u := ⟨rfl,fun a ha => Function.update_of_ne (by omega) _ _⟩
    obtain ⟨m,t,out,et,mb,ft,ot,res⟩ := node_run hw hl hb hc hd (fu.layout lay)
      ((fu.2 _ (by decide)).trans h8) ((fu.2 _ (by decide)).trans h12)
      (by simp [u,NatState.put]) ((fu.2 _ (by decide)).trans h53) ((fu.2 _ (by decide)).trans h54)
    refine ⟨_,_,out,.yes ok (by change 0< s.mem r%2;omega) (.seq eu (.seq et (.skip _))),by omega,fu.trans ft,ot,res⟩
  · rw [if_neg odd]
    refine ⟨_,_,[],.no ok (by change s.mem r%2≤0;omega) (.skip _),by omega,⟨rfl,fun _ _=>rfl⟩,by simp,Batch.nil _ _ _ _⟩

def OutsideWalk (s t : NatState) := t.input=s.input ∧ ∀ j, j<8 ∨ 56< j → t.mem j=s.mem j
theorem OutsideWalk.trans {u : NatState} (h : OutsideWalk s t) (g : OutsideWalk t u) : OutsideWalk s u :=
  ⟨g.1.trans h.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩
theorem NodeFrame.walk (h : NodeFrame s t) : OutsideWalk s t :=
  ⟨h.1,fun j hj => h.2 j (by omega)⟩
theorem OutsideWalk.layout (h : OutsideWalk s t) (hs : Layout s.mem pts S) : Layout t.mem pts S := by
  have hf : ∀ f l b i, t.mem (addr f l b i) = s.mem (addr f l b i) :=
    fun _ _ _ _=>h.2 _ (.inr (by unfold addr;omega))
  simpa only [Layout,hf,h.2 4 (by decide)] using hs
end DynApproxIdx.Main.RangeTree.RAM.Report

namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
variable {pts : Points} {S : Set ℕ} {l lo hi c d σ : ℕ} {s t : NatState}

theorem walk_run (hw : BoundedWords (pointWords pts) σ)
    (hc : c< cap σ) (hd : d< cap σ) (fuel : ℕ)
    (hl : l+fuel=H pts.length) (small : hi<2^fuel)
    (loFit : lo≤ pts.length) (hiFit : hi*2^l≤ pts.length)
    (lay : Layout s.mem pts S) (h8 : s.mem 8=2^l) (h12 : s.mem 12=l)
    (h53 : s.mem 53=c) (h54 : s.mem 54=d) (h55 : s.mem 55=lo) (h56 : s.mem 56=hi) :
    ∃ m t out, BEval (cap σ) walk s m t ∧ m≤(9+64*H pts.length)*fuel+5*out.length+1 ∧
      OutsideWalk s t ∧ t.output=s.output++out ∧ Batch pts S c d (cover fuel l lo hi) out := by
  have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
  have pn := Delete.length_lt_cap hw
  induction fuel generalizing l lo hi s with
  | zero =>
    simp only [pow_zero] at small
    refine ⟨_,_,[],.stop ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 56≤ s.mem 55;omega),by simp,⟨rfl,fun _ _=>rfl⟩,by simp,?_⟩
    rw [cover];exact Batch.nil _ _ _ _
  | succ fuel ih =>
    have hiBound := (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos l)).trans hiFit
    have ok : (reg 55).small (cap σ) s.mem ∧ (reg 56).small (cap σ) s.mem :=
      ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
    rw [cover]
    by_cases go : lo< hi
    · rw [if_pos go]
      have heightOk : l≤ height pts.length := by unfold H at hl;omega
      have left : lo*2^l< pts.length := (Nat.mul_lt_mul_of_pos_right go (Nat.two_pow_pos l)).trans_le hiFit
      have right : (hi-1)*2^l< pts.length :=
        (Nat.mul_lt_mul_of_pos_right (by omega : hi-1< hi) (Nat.two_pow_pos l)).trans_le hiFit
      obtain ⟨m,u,us,eu,mb,fu,ou,bu⟩ := choose_run hw heightOk left hc hd lay h8 h12 h53 h54
        (reg 55) (by decide) h55 (by omega) ok.1 h55
      have u8 := (fu.2 _ (by decide)).trans h8
      have u12 := (fu.2 _ (by decide)).trans h12
      have u53 := (fu.2 _ (by decide)).trans h53
      have u54 := (fu.2 _ (by decide)).trans h54
      have u56 := (fu.2 _ (by decide)).trans h56
      obtain ⟨n,v,vs,ev,nb,fv,ov,bv⟩ := choose_run hw heightOk right hc hd (fu.layout lay)
        u8 u12 u53 u54 (reg 56-1) (by decide) u56 (by omega)
        ⟨⟨.inl (by decide),by omega⟩,by change 1< cap σ;omega⟩
        (by change u.mem 56-1=hi-1;omega)
      have f := fu.trans fv
      let a := v.put 55 ((lo+1)/2)
      let b := a.put 56 (hi/2)
      let e := b.put 12 (l+1)
      let z := e.put 8 (2^(l+1))
      have pw : 2^l≤ pts.length := (Nat.le_mul_of_pos_left _ (by omega : 0< hi)).trans hiFit
      have tl := Nat.lt_two_pow_self (n:=l)
      have ea : BEval (cap σ) (.set 55 ((reg 55+1)/2)) v 1 a := by
        have vl := (f.2 _ (by decide)).trans h55
        have eq : ((reg 55+1)/2 : Expr).eval v.mem=(lo+1)/2 := by change (v.mem 55+1)/2=_;rw [vl]
        unfold a;rw [←eq]
        exact .set ⟨⟨⟨.inl (by decide),by omega⟩,by change 1< cap σ;omega⟩,by change 2< cap σ;omega⟩
      have eb : BEval (cap σ) (.set 56 (reg 56/2)) a 1 b := by
        have vh := (f.2 _ (by decide)).trans h56
        have ah : a.mem 56=hi := by simp [a,NatState.put,vh]
        have eq : (reg 56/2 : Expr).eval a.mem=hi/2 := by change a.mem 56/2=_;rw [ah]
        unfold b;rw [←eq]
        exact .set ⟨⟨.inl (by decide),by omega⟩,by change 2< cap σ;omega⟩
      have ee : BEval (cap σ) (incr 12) b 1 e := by
        have vl := (f.2 _ (by decide)).trans h12
        have bl : b.mem 12=l := by simp [b,a,NatState.put,vl]
        have eq : (reg 12+1 : Expr).eval b.mem=l+1 := by change b.mem 12+1=_;rw [bl]
        unfold e;rw [←eq]
        exact .set ⟨⟨.inl (by decide),by omega⟩,by change 1< cap σ;omega⟩
      have ez : BEval (cap σ) (.set 8 (2*reg 8)) e 1 z := by
        have v8 := (f.2 _ (by decide)).trans h8
        have e8 : e.mem 8=2^l := by simp [e,b,a,NatState.put,v8]
        have eq : (2*reg 8 : Expr).eval e.mem=2^(l+1) := by change 2*e.mem 8=_;rw [e8,pow_succ']
        unfold z;rw [←eq]
        exact .set ⟨by change 2< cap σ;omega,.inl (by decide),by omega⟩
      have fz : OutsideWalk s z := by
        apply f.walk.trans
        refine ⟨rfl,?_⟩
        intro i h
        simp [z,e,b,a,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
      have next : hi/2*2^(l+1)≤ pts.length := by
        rw [pow_succ',←Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self hi 2)).trans hiFit
      have nextHi : hi/2<2^fuel := by rw [Nat.div_lt_iff_lt_mul (by decide : 0<2),←pow_succ];exact small
      have v53 := (f.2 _ (by decide)).trans h53
      have v54 := (f.2 _ (by decide)).trans h54
      obtain ⟨k,t,ts,et,kb,ft,ot,bt⟩ := ih (l:=l+1) (hi:=hi/2) (lo:=(lo+1)/2)
        (by omega) nextHi (by omega) next (fz.layout lay)
        (by simp [z,NatState.put]) (by simp [z,e,NatState.put])
        (by simp [z,e,b,a,NatState.put,v53]) (by simp [z,e,b,a,NatState.put,v54])
        (by simp [z,e,b,a,NatState.put]) (by simp [z,e,b,NatState.put])
      refine ⟨_,_,us++vs++ts,.more ok (by change s.mem 55< s.mem 56;omega)
        (.seq eu (.seq ev (.seq ea (.seq eb (.seq ee (.seq ez (.skip _))))))) et,
        ?_,fz.trans ft,?_,(bu.append bv).append bt⟩
      · simp only [List.length_append,Nat.mul_succ];omega
      · rw [ot];change v.output++ts=_
        rw [ov,ou];simp
    · rw [if_neg go]
      exact ⟨_,_,[],.stop ok (by change s.mem 56≤ s.mem 55;omega),by omega,⟨rfl,fun _ _=>rfl⟩,by simp,Batch.nil _ _ _ _⟩
end DynApproxIdx.Main.RangeTree.RAM.Report

namespace DynApproxIdx.Main.RangeTree.RAM.Report
open DynApproxIdx.Main.RangeTree
open DynApproxIdx.Main.IndexEntry.QueryRecovery
open DynBrooks
open Expr (reg)
open Classical
open LiveCalls
set_option maxRecDepth 8000
set_option maxHeartbeats 3600000
variable {pts : Points} {S : Set ℕ} {a b c d σ : ℕ} {s t : NatState}

theorem report_body (hw : BoundedWords (pointWords pts) σ)
    (args : BoundedWords [a,b,c,d] σ) (lay : Layout s.mem pts S) (tail : List ℕ)
    (input : s.input=[a,b,c,d]++tail) :
    ∃ n t out, BEval (cap σ) reportCmd s n t ∧ n≤100*(H pts.length^2+out.length) ∧
      Layout t.mem pts S ∧ t.input=tail ∧ t.output=s.output++out ∧ AllAnswer pts S a b c d out := by
  have bg : 128< cap σ := lt_of_lt_of_le (by decide : 128 < (3:ℕ)^8) (Nat.pow_le_pow_left (by omega) 8)
  have pn := Delete.length_lt_cap hw
  have cap' : σ+3≤ cap σ := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0< σ+3) (by decide : 1≤8)
  have ha := args a (by simp)
  have hb := args b (by simp)
  have hc := args c (by simp)
  have hd := args d (by simp)
  let u := {s.put 51 a with input:=b::c::d::tail}
  let v := {u.put 52 b with input:=c::d::tail}
  let w := {v.put 53 c with input:=d::tail}
  let x := {w.put 54 d with input:=tail}
  have eu : BEval (cap σ) (.read 51) s 1 u := .read input (by omega)
  have ev : BEval (cap σ) (.read 52) u 1 v := .read rfl (by omega)
  have ew : BEval (cap σ) (.read 53) v 1 w := .read rfl (by omega)
  have ex : BEval (cap σ) (.read 54) w 1 x := .read rfl (by omega)
  have x51 : x.mem 51=a := by simp [x,w,v,u,NatState.put]
  have x52 : x.mem 52=b := by simp [x,w,v,NatState.put]
  have x53 : x.mem 53=c := by simp [x,w,NatState.put]
  have x54 : x.mem 54=d := by simp [x,NatState.put]
  have xl : Layout x.mem pts S := by
    have hf : ∀ f l b i, x.mem (addr f l b i) = s.mem (addr f l b i) := by
      intro f l b i
      have le : 128≤ addr f l b i := Nat.le_add_right _ _
      simp [x,w,v,u,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
    have x4 : x.mem 4=s.mem 4 := by simp [x,w,v,u,NatState.put]
    simpa only [Layout,hf,x4] using lay
  obtain ⟨m,y,ey,mb,y55,y56,rank,yl,yi,yo,yf⟩ :=
    paired_primary_search pts (cap σ) (H pts.length) S x xl bg (by omega)
      (fun i hi => (coord_bound hw hi).1) (by omega) (by omega) (lt_two_pow_height_succ _ _ le_rfl)
  rw [x51,x52] at rank
  let z := y.put 12 0
  let r := z.put 8 1
  have ez : BEval (cap σ) (.set 12 0) y 1 z := .set (by change 0< cap σ;omega)
  have er : BEval (cap σ) (.set 8 1) z 1 r := .set (by change 1< cap σ;omega)
  have rf : OutsideWalk y r := by
    refine ⟨rfl,?_⟩
    intro i h
    simp [r,z,NatState.put,Function.update_apply];split_ifs <;> first | rfl | omega
  have y53 := (yf 53 (by decide) (by decide) (by decide)).trans x53
  have y54 := (yf 54 (by decide) (by decide) (by decide)).trans x54
  obtain ⟨n,t,out,et,nb,ft,ot,res⟩ := walk_run hw (c:=c) (d:=d) (l:=0) (hi:=y.mem 56) (lo:=y.mem 55)
    (by omega) (by omega) (H pts.length) (Nat.zero_add _) (lt_two_pow_height_succ _ _ y56)
    y55 (by simpa using y56) (rf.layout yl) (by simp [r,NatState.put]) (by simp [r,z,NatState.put])
    (by simp [r,z,NatState.put,y53]) (by simp [r,z,NatState.put,y54]) (by simp [r,z,NatState.put]) (by simp [r,z,NatState.put])
  have answer := report_exact pts S a b c d _ _ _ out (lt_two_pow_height_succ _ _ y56) rank res
  have hpos : 1≤ H pts.length := Nat.le_add_left _ _
  have hsq : H pts.length≤ H pts.length^2 := by nlinarith
  unfold primaryPair cmds at ey
  cases ey with
  | seq e1 e =>
    cases e with
    | seq e2 e =>
      cases e with
      | seq e3 e =>
        cases e with
        | seq e4 e =>
          cases e
          refine ⟨_,_,out,.seq eu (.seq ev (.seq ew (.seq ex (.seq e1 (.seq e2 (.seq e3
            (.seq e4 (.seq ez (.seq er (.seq et (.skip _))))))))))),?_,ft.layout (rf.layout yl),
            ft.1.trans yi,ot.trans (congrArg (fun ys=>ys++out) yo),answer⟩
          nlinarith

theorem report_room : reportCmd.room := by
  simp only [reportCmd,reportNode,lowerBound,seekSlot,cmds,incr,Cmd.room,List.foldr]
  repeat' first | apply And.intro | decide | exact True.intro

theorem report_nostore : StoreFree reportCmd := by
  simp [StoreFree,reportCmd,reportNode,lowerBound,seekSlot,cmds,incr]

theorem physical_report (link : TracedLinkSpec) : LiveCalls.ReportSpec := by
  refine ⟨8*(reportCmd.degree+1),(reportCmd.emit.size+2)*100,by positivity,by positivity,?_⟩
  intro pts S a b c d σ w pc P η start tail _ rep call entry code input
  let s : NatState := ⟨fun j => (start.mem j).toNat,start.input,start.output⟩
  have lay : Layout s.mem pts S := rep
  obtain ⟨n,t,out,ex,bound,lyt,ti,to',answer⟩ := report_body call.1 call.2.1 lay tail input
  have tr := texec_of_beval_storefree ∅ ex report_nostore
  have init : Matches s (view start) := ⟨fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨k,kb,exit',mt,inside,frame⟩ := link reportCmd report_room σ w call.2.2 ∅
    _ _ n tr P η pc start entry code init
  have same : ∀ j≤ k, ∀ a, 128≤ a → (run P η start j).mem a=start.mem a :=
    fun j hj a ha => (frame j hj).2 a ha (by simp)
  refine ⟨k,out,?_,⟨exit',inside,fun j hj => (frame j hj).1⟩,mt.input.trans ti,mt.output.trans to',
    answer,Delete.agree_represents mt lyt,same,fun j hj => Delete.used_bound start _
      (fun a ha z => (same j hj a ha).trans z)⟩
  exact kb.trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ bound)

theorem erase_report_pair (link : CommandLinkSpec) : LiveCalls.EraseSpec ∧ LiveCalls.ReportSpec :=
  ⟨Delete.erase_of_command_link link,physical_report (traced_link_of_command_link link)⟩
end DynApproxIdx.Main.RangeTree.RAM.Report

theorem solution :
    DynApproxIdx.Main.RangeTree.LiveCalls.EraseSpec ∧ DynApproxIdx.Main.RangeTree.LiveCalls.ReportSpec :=
  DynApproxIdx.Main.RangeTree.RAM.Report.erase_report_pair DynApproxIdx.Main.native_command_link
