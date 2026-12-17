-- Prove2me | solution 1 for Prove2MeLiang03102.exact_periods
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T15:57:30.084574+00:00
-- url     : https://prove2.me/submissions/e1a5a161-d5fc-4553-8eaf-0211f43972bc

import Definitions.hex_90.hex_b8.Def_Prove2MeLiang03102

open Prove2MeLiang03102

namespace C102

def opts (h : ℕ) : List ℕ :=
  (if h = 1 ∨ h = 2 then [0] else []) ++ (if 1 < h then [h-1] else []) ++
    (if 4 < h then [h-4] else [])

theorem mem_opts {h h' : ℕ} : h' ∈ opts h ↔ Allowed h h' := by
  unfold opts Allowed
  by_cases h1 : h = 1 ∨ h = 2 <;> by_cases h2 : 1 < h <;> by_cases h3 : 4 < h <;>
    simp [h1, h2, h3] <;> omega

theorem lt_of_mem_opts {h h' : ℕ} (hm : h' ∈ opts h) : h' < h := by
  rw [mem_opts] at hm; unfold Allowed at hm; omega

theorem opts_big {h : ℕ} (hh : 5 ≤ h) : opts h = [h-1, h-4] := by
  unfold opts
  have h1 : ¬ (h = 1 ∨ h = 2) := by omega
  simp [h1, show 1 < h by omega, show 4 < h by omega]

def tbl : List (List ℕ) :=
  [[5813, 5815, 7926, 6870, 6870, 6870, 6870, 6870, 6870, 6870, 6870, 6870, 6870, 6870, 6870, 6870],
   [3438, 2906, 8191, 5549, 5549, 3435, 3435, 7663, 5549, 5549, 5549, 5549, 5549, 5549, 5549, 5549],
   [7131, 8191, 5549, 3963, 3963, 8191, 6077, 6077, 3963, 3963, 8191, 8191, 3963, 3963, 3967, 3967]]

def T (a m g : ℕ) : Bool := ((tbl.getD a []).getD m 0).testBit g

def nm (m : ℕ) : ℕ := if m < 12 then m else 12 + (m - 12) % 4
def ng (g : ℕ) : ℕ := if g < 8 then g else 8 + (g - 8) % 5

def out (a x y : ℕ) : Bool :=
  if x ≤ y then T a (nm x) (ng (y - x)) else T a (nm y) (ng (x - y))

def rec (a x y : ℕ) : Bool :=
  ((opts a).isEmpty && (opts x).isEmpty && (opts y).isEmpty) ||
    (opts a).any (fun a' => !out a' x y) || (opts x).any (fun x' => !out a x' y) ||
    (opts y).any (fun y' => !out a x y')

theorem fin_check : ∀ a < 3, ∀ x < 40, ∀ y < 40, rec a x y = out a x y := by
  decide +kernel

/-- Congruence for `out` through the normalized key. -/
theorem out_congr (a : ℕ) {x y x' y' : ℕ}
    (h : (x ≤ y ↔ x' ≤ y') ∧ (x ≤ y → nm x = nm x' ∧ ng (y - x) = ng (y' - x')) ∧
      (¬ x ≤ y → nm y = nm y' ∧ ng (x - y) = ng (x' - y'))) :
    out a x y = out a x' y' := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold out
  by_cases hxy : x ≤ y
  · have := h2 hxy
    rw [if_pos hxy, if_pos (h1.mp hxy), this.1, this.2]
  · have := h3 hxy
    rw [if_neg hxy, if_neg (fun h => hxy (h1.mpr h)), this.1, this.2]

theorem any_congr_mem {l : List ℕ} {f g : ℕ → Bool} (h : ∀ z ∈ l, f z = g z) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.any_cons]
    rw [h z (by simp), ih (fun w hw => h w (by simp [hw]))]

theorem rec_down {a x y : ℕ} (hx : 20 ≤ x) (hy : 20 ≤ y) :
    rec a x y = rec a (x - 4) (y - 4) := by
  unfold rec
  rw [opts_big (h := x) (by omega), opts_big (h := y) (by omega),
    opts_big (h := x - 4) (by omega), opts_big (h := y - 4) (by omega)]
  have e0 : (fun a' => !out a' x y) = (fun a' => !out a' (x - 4) (y - 4)) := by
    funext a'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e1 : out a (x - 1) y = out a (x - 4 - 1) (y - 4) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e2 : out a (x - 4) y = out a (x - 4 - 4) (y - 4) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e3 : out a x (y - 1) = out a (x - 4) (y - 4 - 1) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e4 : out a x (y - 4) = out a (x - 4) (y - 4 - 4) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, Bool.and_false,
    Bool.false_or, Bool.or_false, e0, e1, e2, e3, e4]

theorem rec_gap_y {a x y : ℕ} (h : x + 17 ≤ y) :
    rec a x y = rec a x (y - 5) := by
  unfold rec
  rw [opts_big (h := y) (by omega), opts_big (h := y - 5) (by omega)]
  have e0 : (fun a' => !out a' x y) = (fun a' => !out a' x (y - 5)) := by
    funext a'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e1 : (opts x).any (fun x' => !out a x' y) =
      (opts x).any (fun x' => !out a x' (y - 5)) := by
    apply any_congr_mem
    intro z hz
    have := lt_of_mem_opts hz
    congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e3 : out a x (y - 1) = out a x (y - 5 - 1) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e4 : out a x (y - 4) = out a x (y - 5 - 4) := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, Bool.and_false,
    Bool.false_or, Bool.or_false, e0, e1, e3, e4]

theorem rec_gap_x {a x y : ℕ} (h : y + 17 ≤ x) :
    rec a x y = rec a (x - 5) y := by
  unfold rec
  rw [opts_big (h := x) (by omega), opts_big (h := x - 5) (by omega)]
  have e0 : (fun a' => !out a' x y) = (fun a' => !out a' (x - 5) y) := by
    funext a'; congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e1 : (opts y).any (fun y' => !out a x y') =
      (opts y).any (fun y' => !out a (x - 5) y') := by
    apply any_congr_mem
    intro z hz
    have := lt_of_mem_opts hz
    congr 1; (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e3 : out a (x - 1) y = out a (x - 5 - 1) y := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  have e4 : out a (x - 4) y = out a (x - 5 - 4) y := by (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
  simp only [List.any_cons, List.any_nil, List.isEmpty_cons, Bool.and_false,
    Bool.false_or, Bool.or_false, e0, e1, e3, e4]

theorem rec_eq : ∀ n a x y, a < 3 → x + y ≤ n → rec a x y = out a x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a x y ha hn
    by_cases hfin : x < 40 ∧ y < 40
    · exact fin_check a ha x hfin.1 y hfin.2
    by_cases hbig : 20 ≤ x ∧ 20 ≤ y
    · rw [rec_down hbig.1 hbig.2, ih (x + y - 8) (by omega) a (x - 4) (y - 4) ha (by omega)]
      (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
    by_cases hy : x + 17 ≤ y
    · rw [rec_gap_y hy, ih (x + y - 5) (by omega) a x (y - 5) ha (by omega)]
      (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))
    · have hx : y + 17 ≤ x := by omega
      rw [rec_gap_x hx, ih (x + y - 5) (by omega) a (x - 5) y ha (by omega)]
      (apply out_congr; refine ⟨by omega, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ((try simp only [nm, ng]) <;> (try split_ifs) <;> omega))

theorem rec_eq' {a x y : ℕ} (ha : a < 3) : rec a x y = out a x y :=
  rec_eq _ a x y ha le_rfl

theorem step_iff {a x y : ℕ} {Q : List ℕ} :
    Step [a, x, y] Q ↔ (∃ a' ∈ opts a, Q = [a', x, y]) ∨ (∃ x' ∈ opts x, Q = [a, x', y]) ∨
      (∃ y' ∈ opts y, Q = [a, x, y']) := by
  constructor
  · rintro ⟨l, r, h, h', hP, hQ, hA⟩
    rw [← mem_opts] at hA
    rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨s, l⟩⟩⟩
    · simp at hP; obtain ⟨rfl, rfl⟩ := hP; subst hQ; exact Or.inl ⟨h', hA, rfl⟩
    · simp at hP; obtain ⟨rfl, rfl, rfl⟩ := hP; subst hQ; exact Or.inr (Or.inl ⟨h', hA, rfl⟩)
    · simp at hP; obtain ⟨rfl, rfl, rfl, rfl⟩ := hP; subst hQ
      exact Or.inr (Or.inr ⟨h', hA, rfl⟩)
    · simp at hP
  · rintro (⟨a', hm, rfl⟩ | ⟨x', hm, rfl⟩ | ⟨y', hm, rfl⟩) <;> rw [mem_opts] at hm
    · exact ⟨[], [x, y], a, a', rfl, rfl, hm⟩
    · exact ⟨[a], [y], x, x', rfl, rfl, hm⟩
    · exact ⟨[a, x], [], y, y', rfl, rfl, hm⟩

theorem wins_iff : ∀ f a x y, a < 3 → a + x + y ≤ f →
    (winsUpTo f [a, x, y] ↔ out a x y = true) := by
  intro f
  induction f with
  | zero =>
    intro a x y ha hs
    have : a = 0 ∧ x = 0 ∧ y = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    simp [winsUpTo]; decide
  | succ f ih =>
    intro a x y ha hs
    rw [← rec_eq' ha]
    simp only [winsUpTo]
    unfold rec
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true]
    have hno : (¬ ∃ Q, Step [a, x, y] Q) ↔ (opts a = [] ∧ opts x = []) ∧ opts y = [] := by
      simp only [step_iff, List.eq_nil_iff_forall_not_mem]
      constructor
      · intro h
        refine ⟨⟨fun z hz => h ⟨_, Or.inl ⟨z, hz, rfl⟩⟩, fun z hz => h ⟨_, Or.inr (Or.inl ⟨z, hz, rfl⟩)⟩⟩,
          fun z hz => h ⟨_, Or.inr (Or.inr ⟨z, hz, rfl⟩)⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨Q, (⟨z, hz, -⟩ | ⟨z, hz, -⟩ | ⟨z, hz, -⟩)⟩
        exacts [h1 z hz, h2 z hz, h3 z hz]
    rw [hno]
    have hex : (∃ Q, Step [a, x, y] Q ∧ ¬ winsUpTo f Q) ↔
        ((∃ z ∈ opts a, out z x y = false) ∨ (∃ z ∈ opts x, out a z y = false)) ∨
          ∃ z ∈ opts y, out a x z = false := by
      simp only [step_iff]
      constructor
      · rintro ⟨Q, (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩), hw⟩
        · have := lt_of_mem_opts hz
          rw [ih z x y (by omega) (by omega)] at hw
          exact Or.inl (Or.inl ⟨z, hz, by simpa using hw⟩)
        · have := lt_of_mem_opts hz
          rw [ih a z y ha (by omega)] at hw
          exact Or.inl (Or.inr ⟨z, hz, by simpa using hw⟩)
        · have := lt_of_mem_opts hz
          rw [ih a x z ha (by omega)] at hw
          exact Or.inr ⟨z, hz, by simpa using hw⟩
      · rintro ((⟨z, hz, hw⟩ | ⟨z, hz, hw⟩) | ⟨z, hz, hw⟩)
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inl ⟨z, hz, rfl⟩, by rw [ih z x y (by omega) (by omega)]; simp [hw]⟩
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inr (Or.inl ⟨z, hz, rfl⟩), by rw [ih a z y ha (by omega)]; simp [hw]⟩
        · have := lt_of_mem_opts hz
          exact ⟨_, Or.inr (Or.inr ⟨z, hz, rfl⟩), by rw [ih a x z ha (by omega)]; simp [hw]⟩
    rw [hex]
    simp only [or_assoc]

theorem winning_iff (m g : ℕ) : winning [2, m, m + g] ↔ out 2 m (m + g) = true := by
  unfold winning
  exact wins_iff _ 2 m (m + g) (by norm_num) (by simp; omega)

theorem winning_iff' {m y : ℕ} (h : m ≤ y) :
    winning [2, m, y] ↔ T 2 (nm m) (ng (y - m)) = true := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [winning_iff]; unfold out; rw [if_pos (by omega)]

theorem out_diag (m g : ℕ) : out 2 m (m + g) = T 2 (nm m) (ng g) := by
  unfold out; rw [if_pos (by omega)]; congr 2; omega

end C102

open C102 in
theorem solution :
    IsLeast {p | 0 < p ∧ DiagonalPeriod p} 4 ∧
    IsLeast {p | 0 < p ∧ EdgePeriod p} 5 := by
  refine ⟨⟨⟨by norm_num, 12, fun m g hm => ?_⟩, ?_⟩, ⟨⟨by norm_num, 8, fun g hg => ?_⟩, ?_⟩⟩
  · have e : nm (m + 4) = nm m := by unfold nm; split_ifs <;> omega
    rw [show m + g + 4 = (m + 4) + g by omega, winning_iff, winning_iff, out_diag, out_diag, e]
  · rintro p ⟨hp, b, hb⟩
    by_contra hlt
    push Not at hlt
    have hv : ∀ m y c, m = 4 * (b + 3) + c → c < 4 → y = m + 2 →
        (winning [2, m, y] ↔ T 2 (12 + c) 2 = true) := by
      intro m y c hm hc hy
      rw [winning_iff' (by omega), show y - m = 2 by omega]
      have : nm m = 12 + c := by unfold nm; split_ifs <;> omega
      rw [this]; rfl
    interval_cases p
    · have h := hb (4 * (b + 3) + 1) 2 (by omega)
      rw [hv (4 * (b + 3) + 1) (4 * (b + 3) + 1 + 2) 1 (by omega) (by norm_num) (by omega),
        hv (4 * (b + 3) + 1 + 1) (4 * (b + 3) + 1 + 2 + 1) 2 (by omega) (by norm_num)
          (by omega)] at h
      revert h; decide
    · have h := hb (4 * (b + 3) + 0) 2 (by omega)
      rw [hv (4 * (b + 3) + 0) (4 * (b + 3) + 0 + 2) 0 (by omega) (by norm_num) (by omega),
        hv (4 * (b + 3) + 0 + 2) (4 * (b + 3) + 0 + 2 + 2) 2 (by omega) (by norm_num)
          (by omega)] at h
      revert h; decide
    · have h := hb (4 * (b + 3) + 0) 2 (by omega)
      rw [hv (4 * (b + 3) + 0) (4 * (b + 3) + 0 + 2) 0 (by omega) (by norm_num) (by omega),
        hv (4 * (b + 3) + 0 + 3) (4 * (b + 3) + 0 + 2 + 3) 3 (by omega) (by norm_num)
          (by omega)] at h
      revert h; decide
  · have e : ng (g + 5) = ng g := by unfold ng; split_ifs <;> omega
    rw [show 2 + g + 5 = 2 + (g + 5) by omega, winning_iff, winning_iff, out_diag, out_diag, e]
  · rintro p ⟨hp, b, hb⟩
    by_contra hlt
    push Not at hlt
    have hv : ∀ y k, 10 ≤ y → (y - 10) % 5 = k → (winning [2, 2, y] ↔ T 2 2 (8 + k) = true) := by
      intro y k hy hk
      rw [winning_iff' (by omega)]
      have : ng (y - 2) = 8 + k := by unfold ng; split_ifs <;> omega
      rw [this]; rfl
    interval_cases p
    · have h := hb (5 * (b + 2) + 0) (by omega)
      rw [hv (2 + (5 * (b + 2) + 0)) 2 (by omega) (by omega),
        hv (2 + (5 * (b + 2) + 0) + 1) 3 (by omega) (by omega)] at h
      revert h; decide
    · have h := hb (5 * (b + 2) + 1) (by omega)
      rw [hv (2 + (5 * (b + 2) + 1)) 3 (by omega) (by omega),
        hv (2 + (5 * (b + 2) + 1) + 2) 0 (by omega) (by omega)] at h
      revert h; decide
    · have h := hb (5 * (b + 2) + 3) (by omega)
      rw [hv (2 + (5 * (b + 2) + 3)) 0 (by omega) (by omega),
        hv (2 + (5 * (b + 2) + 3) + 3) 3 (by omega) (by omega)] at h
      revert h; decide
    · have h := hb (5 * (b + 2) + 0) (by omega)
      rw [hv (2 + (5 * (b + 2) + 0)) 2 (by omega) (by omega),
        hv (2 + (5 * (b + 2) + 0) + 4) 1 (by omega) (by omega)] at h
      revert h; decide
