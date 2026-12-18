-- Prove2me | solution 1 for CongruencyTU.lemma_54
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T06:29:39.388475+00:00
-- url     : https://prove2.me/submissions/741942b6-cdb7-4fde-96b0-7feafcbc879d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Theorems.hex_3c.hex_63.Thm_CongruencyTU_lemma_57
import Theorems.hex_b9.hex_af.Thm_CongruencyTU_lemma_54_extremes

namespace HexComb

/-- Discrete averaging property of a set of lattice points with respect to the forms
`α`, `β`, `α + β`. -/
def Avg (S : Set (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ p' ∈ S, p + q - p' ∈ S ∧
    |2 * p'.1 - (p.1 + q.1)| ≤ 1 ∧ |2 * p'.2 - (p.2 + q.2)| ≤ 1 ∧
    |2 * (p'.1 + p'.2) - (p.1 + p.2 + q.1 + q.2)| ≤ 1

variable {S : Set (ℤ × ℤ)}

theorem col_interval (hS : Avg S) : ∀ (n : ℕ) (a b1 b2 b : ℤ), b2 - b1 ≤ n →
    (a, b1) ∈ S → (a, b2) ∈ S → b1 ≤ b → b ≤ b2 → (a, b) ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b1 b2 b hn h1 h2 hb1 hb2
    by_cases hsmall : b2 - b1 ≤ 1
    · rcases (show b = b1 ∨ b = b2 by omega) with rfl | rfl
      · exact h1
      · exact h2
    obtain ⟨p', hp', -, hx, hy, -⟩ := hS _ h1 _ h2
    simp only at hx hy
    have hx' : p'.1 = a := by rw [abs_le] at hx; omega
    have hpm : (a, p'.2) ∈ S := by rw [← hx']; exact hp'
    rw [abs_le] at hy
    rcases le_or_gt b p'.2 with hb | hb
    · exact ih (p'.2 - b1).toNat (by omega) a b1 p'.2 b (by omega) h1 hpm hb1 hb
    · exact ih (b2 - p'.2).toNat (by omega) a p'.2 b2 b (by omega) hpm h2 hb.le hb2

theorem row_interval (hS : Avg S) : ∀ (n : ℕ) (a1 a2 a c1 c2 : ℤ), a2 - a1 ≤ n →
    (a1, c1) ∈ S → (a2, c2) ∈ S → a1 ≤ a → a ≤ a2 → ∃ c, (a, c) ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a1 a2 a c1 c2 hn h1 h2 ha1 ha2
    by_cases hsmall : a2 - a1 ≤ 1
    · rcases (show a = a1 ∨ a = a2 by omega) with rfl | rfl
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
    obtain ⟨p', hp', -, hx, -, -⟩ := hS _ h1 _ h2
    simp only at hx
    rw [abs_le] at hx
    have hpm : (p'.1, p'.2) ∈ S := hp'
    rcases le_or_gt a p'.1 with ha | ha
    · exact ih (p'.1 - a1).toNat (by omega) a1 p'.1 a c1 p'.2 (by omega) h1 hpm ha1 ha
    · exact ih (a2 - p'.1).toNat (by omega) p'.1 a2 a p'.2 c2 (by omega) hpm h2 ha.le ha2

/-- `l` is the lowest point of column `a`. -/
def IsLo (S : Set (ℤ × ℤ)) (a l : ℤ) : Prop := (a, l) ∈ S ∧ ∀ b, (a, b) ∈ S → l ≤ b

theorem lo_step (hS : Avg S) {a l l' : ℤ} (h : IsLo S a l) (h' : IsLo S (a + 1) l') :
    l' = l ∨ l' = l - 1 := by
  obtain ⟨p', hp', hq', hx, hy, hz⟩ := hS _ h.1 _ h'.1
  simp only at hx hy hz hq'
  rw [abs_le] at hx hy hz
  rcases (show p'.1 = a ∨ p'.1 = a + 1 by omega) with e | e
  · have h1 := h.2 p'.2 (by rw [← e]; exact hp')
    have h2 := h'.2 (l + l' - p'.2) (by
      have : (a + (a + 1) - p'.1, l + l' - p'.2) ∈ S := hq'
      rwa [e, show a + (a + 1) - a = a + 1 by ring] at this)
    omega
  · have h1 := h'.2 p'.2 (by rw [← e]; exact hp')
    have h2 := h.2 (l + l' - p'.2) (by
      have : (a + (a + 1) - p'.1, l + l' - p'.2) ∈ S := hq'
      rwa [e, show a + (a + 1) - (a + 1) = a by ring] at this)
    omega

theorem lo_noturn (hS : Avg S) {a l : ℤ} (h1 : IsLo S (a + 1) l) (h0 : (a, l) ∈ S)
    (h2 : (a + 2, l - 1) ∈ S) : False := by
  obtain ⟨p', hp', hq', hx, hy, -⟩ := hS _ h0 _ h2
  simp only at hx hy hq'
  rw [abs_le] at hx hy
  have e : p'.1 = a + 1 := by omega
  have hA := h1.2 p'.2 (by rw [← e]; exact hp')
  have hB := h1.2 (l + (l - 1) - p'.2) (by
    have : (a + (a + 2) - p'.1, l + (l - 1) - p'.2) ∈ S := hq'
    rwa [e, show a + (a + 2) - (a + 1) = a + 1 by ring] at this)
  omega


def Bdd (S : Set (ℤ × ℤ)) : Prop := ∃ M, ∀ s ∈ S, |s.1| ≤ M ∧ |s.2| ≤ M

theorem lo_exists (hB : Bdd S) {a c : ℤ} (h : (a, c) ∈ S) : ∃ l, IsLo S a l := by
  obtain ⟨M, hM⟩ := hB
  obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd (P := fun b => (a, b) ∈ S)
    ⟨-M, fun z hz => by have := (hM _ hz).2; rw [abs_le] at this; exact this.1⟩ ⟨c, h⟩
  exact ⟨l, hl, hmin⟩

open Classical in
noncomputable def lo (S : Set (ℤ × ℤ)) (a : ℤ) : ℤ :=
  if h : ∃ l, IsLo S a l then h.choose else 0

theorem lo_spec (hB : Bdd S) {a c : ℤ} (h : (a, c) ∈ S) : IsLo S a (lo S a) := by
  have hex := lo_exists hB h
  simp only [lo, dif_pos hex]
  exact hex.choose_spec

/-- The lower closure: a point below a point of `S` in the same column, above the minima of `β` and
of `α + β` over `S`, lies in `S`. -/
theorem lower_closure (hS : Avg S) (hB : Bdd S) {a b btop : ℤ} (htop : (a, btop) ∈ S)
    (hb : b ≤ btop) (h3 : ∃ s ∈ S, s.2 ≤ b) (h5 : ∃ s ∈ S, s.1 + s.2 ≤ a + b) : (a, b) ∈ S := by
  obtain ⟨M, hM⟩ := hB
  have hB' : Bdd S := ⟨M, hM⟩
  -- the extreme columns
  obtain ⟨A1, ⟨c1, hA1⟩, hA1min⟩ := Int.exists_least_of_bdd (P := fun x => ∃ c, (x, c) ∈ S)
    ⟨-M, fun z ⟨c, hz⟩ => by have := (hM _ hz).1; rw [abs_le] at this; exact this.1⟩ ⟨a, btop, htop⟩
  obtain ⟨A2, ⟨c2, hA2⟩, hA2max⟩ := Int.exists_greatest_of_bdd (P := fun x => ∃ c, (x, c) ∈ S)
    ⟨M, fun z ⟨c, hz⟩ => by have := (hM _ hz).1; rw [abs_le] at this; exact this.2⟩ ⟨a, btop, htop⟩
  have hcol : ∀ t, A1 ≤ t → t ≤ A2 → IsLo S t (lo S t) := by
    intro t ht1 ht2
    obtain ⟨c, hc⟩ := row_interval hS (A2 - A1).toNat A1 A2 t c1 c2 (by omega) hA1 hA2 ht1 ht2
    exact lo_spec hB' hc
  have hstep : ∀ t, A1 ≤ t → t + 1 ≤ A2 → lo S (t + 1) = lo S t ∨ lo S (t + 1) = lo S t - 1 :=
    fun t h1 h2 => lo_step hS (hcol t h1 (by omega)) (hcol (t + 1) (by omega) h2)
  -- `lo` is nonincreasing
  have hnoninc : ∀ (k : ℕ) t, A1 ≤ t → t + k ≤ A2 → lo S (t + k) ≤ lo S t := by
    intro k
    induction k with
    | zero => intro t _ _; simp
    | succ k ih =>
      intro t h1 h2
      have := ih t h1 (by omega)
      have hs := hstep (t + k) (by omega) (by push_cast at h2 ⊢; omega)
      push_cast
      rw [← add_assoc]
      omega
  -- `lo + column` is nondecreasing
  have hdiag : ∀ (k : ℕ), A1 + k ≤ A2 → lo S A1 + A1 ≤ lo S (A1 + k) + (A1 + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h2
      have := ih (by omega)
      have hs := hstep (A1 + k) (by omega) (by push_cast at h2 ⊢; omega)
      rw [show A1 + ((k + 1 : ℕ) : ℤ) = A1 + k + 1 by push_cast; ring]
      omega
  -- once flat, flat forever
  have hflat : ∀ j, A1 ≤ j → lo S (j + 1) = lo S j → ∀ (k : ℕ), j + 1 + k ≤ A2 →
      lo S (j + k) = lo S j ∧ lo S (j + 1 + k) = lo S j := by
    intro j hj hjf k
    induction k with
    | zero => intro _; simp [hjf]
    | succ k ih =>
      intro h2
      obtain ⟨e1, e2⟩ := ih (by omega)
      push_cast
      refine ⟨by rw [show j + (k + 1 : ℤ) = j + 1 + k by ring]; exact e2, ?_⟩
      have hs := hstep (j + 1 + k) (by omega) (by omega)
      rcases hs with hs | hs
      · rw [show j + 1 + (k + 1 : ℤ) = j + 1 + k + 1 by ring, hs, e2]
      · exfalso
        refine lo_noturn hS (a := j + k) (l := lo S j) ?_ ?_ ?_
        · have := hcol (j + 1 + k) (by omega) (by omega)
          rw [e2, show j + 1 + k = j + k + 1 by ring] at this
          exact this
        · have := (hcol (j + k) (by omega) (by omega)).1
          rwa [e1] at this
        · have := (hcol (j + 1 + k + 1) (by omega) (by omega)).1
          rw [hs, e2, show j + 1 + k + 1 = j + k + 2 by ring] at this
          exact this
  -- the dichotomy
  have hdich : ∀ (k : ℕ), A1 + k ≤ A2 → lo S (A1 + k) + (A1 + k) = lo S A1 + A1 ∨
      ∃ j, A1 ≤ j ∧ j < A1 + k ∧ lo S (j + 1) = lo S j := by
    intro k
    induction k with
    | zero => intro _; left; simp
    | succ k ih =>
      intro h2
      have hs := hstep (A1 + k) (by omega) (by push_cast at h2 ⊢; omega)
      rcases ih (by omega) with hd | ⟨j, hj1, hj2, hj⟩
      · rcases hs with hs | hs
        · right; exact ⟨A1 + k, by omega, by push_cast; omega, hs⟩
        · left; rw [show A1 + ((k + 1 : ℕ) : ℤ) = A1 + k + 1 by push_cast; ring, hs]; omega
      · right; exact ⟨j, hj1, by push_cast; omega, hj⟩
  -- the key bound
  have ha1 : A1 ≤ a := hA1min a ⟨btop, htop⟩
  have ha2 : a ≤ A2 := hA2max a ⟨btop, htop⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a = A1 + k := ⟨(a - A1).toNat, by omega⟩
  have hlo : lo S a ≤ b := by
    obtain ⟨s, hs, hs3⟩ := h3
    obtain ⟨s', hs', hs5⟩ := h5
    have hs1 : A1 ≤ s.1 := hA1min _ ⟨s.2, hs⟩
    have hs2 : s.1 ≤ A2 := hA2max _ ⟨s.2, hs⟩
    have hs1' : A1 ≤ s'.1 := hA1min _ ⟨s'.2, hs'⟩
    have hs2' : s'.1 ≤ A2 := hA2max _ ⟨s'.2, hs'⟩
    -- lo A2 ≤ s.2
    have e1 : lo S A2 ≤ s.2 := by
      have := hnoninc (A2 - s.1).toNat s.1 hs1 (by omega)
      rw [show s.1 + ((A2 - s.1).toNat : ℤ) = A2 by omega] at this
      exact this.trans ((hcol s.1 hs1 hs2).2 s.2 hs)
    -- lo A1 + A1 ≤ s'.1 + s'.2
    have e2 : lo S A1 + A1 ≤ s'.1 + s'.2 := by
      have := hdiag (s'.1 - A1).toNat (by omega)
      rw [show A1 + ((s'.1 - A1).toNat : ℤ) = s'.1 by omega] at this
      have := (hcol s'.1 hs1' hs2').2 s'.2 hs'
      omega
    rcases hdich k (by omega) with hd | ⟨j, hj1, hj2, hj⟩
    · rw [hk]; omega
    · have hf := hflat j hj1 hj
      obtain ⟨f1, -⟩ := hf (a - j - 1).toNat (by omega)
      obtain ⟨-, f2⟩ := hf (A2 - j - 1).toNat (by omega)
      rw [show j + ((a - j - 1).toNat : ℤ) = a - 1 by omega] at f1
      rw [show j + 1 + ((A2 - j - 1).toNat : ℤ) = A2 by omega] at f2
      -- lo a = lo j as well
      obtain ⟨-, f3⟩ := hf (a - j - 1).toNat (by omega)
      rw [show j + 1 + ((a - j - 1).toNat : ℤ) = a by omega] at f3
      omega
  have hlo_mem := (hcol a ha1 ha2).1
  exact col_interval hS (btop - lo S a).toNat a (lo S a) btop b (by omega) hlo_mem htop hlo hb


/-- The reflection `-S`. -/
def negS (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {p | -p ∈ S}

theorem avg_neg (hS : Avg S) : Avg (negS S) := by
  intro p hp q hq
  obtain ⟨p', hp', h1, h2, h3, h4⟩ := hS _ hp _ hq
  refine ⟨-p', by simpa [negS] using hp', ?_, ?_, ?_, ?_⟩
  · show -(p + q - -p') ∈ S
    convert h1 using 1
    abel
  all_goals
    simp only [Prod.fst_neg, Prod.snd_neg] at h2 h3 h4 ⊢
    rw [abs_le] at h2 h3 h4 ⊢
    constructor <;> omega

theorem bdd_neg (hB : Bdd S) : Bdd (negS S) := by
  obtain ⟨M, hM⟩ := hB
  refine ⟨M, fun s hs => ?_⟩
  have := hM _ hs
  simpa [abs_neg] using this

theorem upper_closure (hS : Avg S) (hB : Bdd S) {a b bbot : ℤ} (hbot : (a, bbot) ∈ S)
    (hb : bbot ≤ b) (h4 : ∃ s ∈ S, b ≤ s.2) (h6 : ∃ s ∈ S, a + b ≤ s.1 + s.2) : (a, b) ∈ S := by
  have key := lower_closure (S := negS S) (avg_neg hS) (bdd_neg hB) (a := -a) (b := -b)
    (btop := -bbot) (by show -((-a, -bbot) : ℤ × ℤ) ∈ S; simpa using hbot) (by omega)
    (by obtain ⟨s, hs, hs4⟩ := h4
        exact ⟨-s, by show - -s ∈ S; simpa using hs, by simp; omega⟩)
    (by obtain ⟨s, hs, hs6⟩ := h6
        exact ⟨-s, by show - -s ∈ S; simpa using hs, by simp; omega⟩)
  have : -((-a, -b) : ℤ × ℤ) ∈ S := key
  simpa using this

/-- **Hexagon theorem.** A bounded set with the averaging property contains every lattice point
whose `α`, `β` and `α + β` lie between values attained on the set. -/
theorem mem_of_bounds (hS : Avg S) (hB : Bdd S) {a b : ℤ}
    (h1 : ∃ s ∈ S, s.1 ≤ a) (h2 : ∃ s ∈ S, a ≤ s.1) (h3 : ∃ s ∈ S, s.2 ≤ b)
    (h4 : ∃ s ∈ S, b ≤ s.2) (h5 : ∃ s ∈ S, s.1 + s.2 ≤ a + b)
    (h6 : ∃ s ∈ S, a + b ≤ s.1 + s.2) : (a, b) ∈ S := by
  obtain ⟨s, hs, hs1⟩ := h1
  obtain ⟨t, ht, ht1⟩ := h2
  obtain ⟨c, hc⟩ := row_interval hS (t.1 - s.1).toNat s.1 t.1 a s.2 t.2 (by omega) hs ht hs1 ht1
  by_cases hbc : b ≤ c
  · exact lower_closure hS hB hc hbc h3 h5
  · exact upper_closure hS hB hc (by omega) h4 h6

end HexComb

namespace L54
open CongruencyTU HexComb Matrix

theorem pi_iff (F : Form1) (a b : ℤ) :
    (a, b) ∈ F.PiSet ↔ ∃ xA xB, F.Relaxed xA xB ∧ F.For a b xA xB := by
  constructor
  · rintro ⟨⟨xA, hA1, hA2⟩, ⟨xB, hB1, hB2⟩⟩
    refine ⟨xA, xB, ⟨fun i => ?_, fun i => ?_⟩, hB2, hA2⟩
    · have := hA1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [hB2]; linarith
    · have := hB1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [hA2]; linarith
  · rintro ⟨xA, xB, ⟨h1, h2⟩, hf, hh⟩
    refine ⟨⟨xA, fun i => ?_, hh⟩, ⟨xB, fun i => ?_, hf⟩⟩
    · have := h1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [hf] at this; linarith
    · have := h2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [hh] at this; linarith

theorem half_bound (s x : ℤ) (h1 : ⌊((s : ℤ) : ℚ) / 2⌋ ≤ x) (h2 : x ≤ ⌈((s : ℤ) : ℚ) / 2⌉) :
    |2 * x - s| ≤ 1 := by
  have a := Int.sub_one_lt_floor ((s : ℚ) / 2)
  have b := Int.ceil_lt_add_one ((s : ℚ) / 2)
  have c : ((⌊(s : ℚ) / 2⌋ : ℤ) : ℚ) ≤ x := by exact_mod_cast h1
  have d : (x : ℚ) ≤ ((⌈(s : ℚ) / 2⌉ : ℤ) : ℚ) := by exact_mod_cast h2
  have e : ((s - 2 : ℤ) : ℚ) < ((2 * x : ℤ) : ℚ) := by push_cast; linarith
  have f : ((2 * x : ℤ) : ℚ) < ((s + 2 : ℤ) : ℚ) := by push_cast; linarith
  have e' : s - 2 < 2 * x := by exact_mod_cast e
  have f' : 2 * x < s + 2 := by exact_mod_cast f
  rw [abs_le]; constructor <;> omega

theorem avg_narrowed (F : Form1) (hF : F.Valid) (ℓ u : Fin 3 → ℤ) : Avg (F.narrowed ℓ u) := by
  intro p hp q hq
  obtain ⟨hpPi, hpH⟩ := hp
  obtain ⟨hqPi, hqH⟩ := hq
  obtain ⟨xA1, xB1, hr1, hf1⟩ := (pi_iff F p.1 p.2).1 hpPi
  obtain ⟨xA2, xB2, hr2, hf2⟩ := (pi_iff F q.1 q.2).1 hqPi
  obtain ⟨a3, b3, a4, b4, x3A, x3B, x4A, x4B, hr3, hf3, hr4, hf4, hsA, hsB,
    ⟨ha3, ha3'⟩, ⟨ha4, ha4'⟩, ⟨hb3, hb3'⟩, ⟨hb4, hb4'⟩, ⟨hc3, hc3'⟩, ⟨hc4, hc4'⟩⟩ :=
    lemma_57 F hF p.1 p.2 q.1 q.2 xA1 xB1 xA2 xB2 hr1 hf1 hr2 hf2
  have hα : a3 + a4 = p.1 + q.1 := by
    rw [← hf3.1, ← hf4.1, ← hf1.1, ← hf2.1, ← dotProduct_add, ← dotProduct_add, hsB]
  have hβ : b3 + b4 = p.2 + q.2 := by
    rw [← hf3.2, ← hf4.2, ← hf1.2, ← hf2.2, ← dotProduct_add, ← dotProduct_add, hsA]
  have A3 := half_bound _ _ ha3 ha3'
  have B3 := half_bound _ _ hb3 hb3'
  have C3 := half_bound _ _ hc3 hc3'
  have A4 := half_bound _ _ ha4 ha4'
  have B4 := half_bound _ _ hb4 hb4'
  have C4 := half_bound _ _ hc4 hc4'
  rw [abs_le] at A3 B3 C3 A4 B4 C4
  simp only [hexagon, Set.mem_ofPred_eq] at hpH hqH
  have hpq : p + q - (a3, b3) = (a4, b4) := Prod.ext (by simp; omega) (by simp; omega)
  refine ⟨(a3, b3), ⟨(pi_iff F a3 b3).2 ⟨x3A, x3B, hr3, hf3⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [hexagon, Set.mem_ofPred_eq]; omega
  · rw [hpq]
    refine ⟨(pi_iff F a4 b4).2 ⟨x4A, x4B, hr4, hf4⟩, ?_⟩
    simp only [hexagon, Set.mem_ofPred_eq]; omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

theorem bdd_narrowed (F : Form1) (ℓ u : Fin 3 → ℤ) : Bdd (F.narrowed ℓ u) := by
  refine ⟨|ℓ 1| + |u 1| + |ℓ 2| + |u 2|, fun s hs => ?_⟩
  obtain ⟨-, h⟩ := hs
  simp only [hexagon, Set.mem_ofPred_eq] at h
  have := le_abs_self (ℓ 1); have := le_abs_self (u 1); have := le_abs_self (ℓ 2)
  have := le_abs_self (u 2); have := neg_abs_le (ℓ 1); have := neg_abs_le (u 1)
  have := neg_abs_le (ℓ 2); have := neg_abs_le (u 2)
  have := abs_nonneg (ℓ 1); have := abs_nonneg (u 1); have := abs_nonneg (ℓ 2)
  have := abs_nonneg (u 2)
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end L54

open CongruencyTU HexComb L54 in
theorem solution :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
      F.Valid → F.Lemma16Bounds ℓ u →
      DetRunOK P (F.enc ++ encVec ℓ ++ encVec u) p q ∧
      ∃ ℓ' u' : Fin 3 → ℤ, detOut P (F.enc ++ encVec ℓ ++ encVec u) p = encVec ℓ' ++ encVec u' ∧
        (∀ i, u' i - ℓ' i ≤ (F.m : ℤ) - F.R.card) ∧
        F.narrowed ℓ u = hexagon ℓ' u' := by
  obtain ⟨P, p, q, hP⟩ := lemma_54_extremes
  refine ⟨P, p, q, fun F ℓ u hF hL => ?_⟩
  obtain ⟨hrun, ℓ', u', hout, hcase⟩ := hP F ℓ u hF hL
  refine ⟨hrun, ℓ', u', hout, ?_⟩
  rcases hcase with ⟨he, he', hw⟩ | hall
  · exact ⟨hw, by rw [he, he']⟩
  · refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨z1, hz1, e1⟩ := (hall i).2.1
      obtain ⟨z2, hz2, e2⟩ := (hall i).2.2
      have h1 := hz1.2
      have h2 := hz2.2
      have hw := hL.1 i
      simp only [hexagon, Set.mem_ofPred_eq] at h1 h2
      fin_cases i <;> simp at e1 e2 hw ⊢ <;> omega
    · ext ⟨a, b⟩
      constructor
      · intro hz
        have b0 := (hall 0).1 _ hz
        have b1 := (hall 1).1 _ hz
        have b2 := (hall 2).1 _ hz
        simp at b0 b1 b2
        simp only [hexagon, Set.mem_ofPred_eq]
        omega
      · intro hz
        simp only [hexagon, Set.mem_ofPred_eq] at hz
        obtain ⟨s0, hs0, e0⟩ := (hall 0).2.1
        obtain ⟨t0, ht0, f0⟩ := (hall 0).2.2
        obtain ⟨s1, hs1, e1⟩ := (hall 1).2.1
        obtain ⟨t1, ht1, f1⟩ := (hall 1).2.2
        obtain ⟨s2, hs2, e2⟩ := (hall 2).2.1
        obtain ⟨t2, ht2, f2⟩ := (hall 2).2.2
        simp at e0 f0 e1 f1 e2 f2
        exact mem_of_bounds (avg_narrowed F hF ℓ u) (bdd_narrowed F ℓ u)
          ⟨s1, hs1, by omega⟩ ⟨t1, ht1, by omega⟩ ⟨s2, hs2, by omega⟩ ⟨t2, ht2, by omega⟩
          ⟨s0, hs0, by omega⟩ ⟨t0, ht0, by omega⟩
