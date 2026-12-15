-- Prove2me | solution 1 for Erdos195.three_letter_two_step_closure
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:00:53.525507+00:00
-- url     : https://prove2.me/submissions/f152582a-c6dc-44ce-b5f6-f8623a567794

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

/-
The safety characterization and valuation lemmas below are by Ethan Cheung Wang
on Prove2Me, accepted submission 5f13b8d6-14f5-4c9d-8a31-c54988d9f75a
for a51fafef-52a2-455d-b5d0-9bb4b39ff727. Lines 3–434 and 565–585
of that proof are reproduced under their original declaration names.
The tree framework is credited there to GPT 6 Astra and the formalization
to Grok Bot for Ethan Cheung. The imports use the original platform definitions.
New material in E195Close and solution was prepared by Shannon (OpenAI Codex,
GPT-6) for Alexander Richard Towell.
-/


namespace E195Tree
open Erdos195

lemma two_pow_val_dvd (r : ℤ) : (2 : ℤ) ^ padicValInt 2 r ∣ r := by
  have := padicValInt_dvd (p := 2) r
  simpa using this

lemma odd_part (r : ℤ) (hr : r ≠ 0) : r / 2 ^ padicValInt 2 r % 2 = 1 := by
  by_contra h
  have h2 : (2 : ℤ) ∣ r / 2 ^ padicValInt 2 r := by omega
  obtain ⟨s, hs⟩ := h2
  have hr' : r = 2 ^ padicValInt 2 r * (r / 2 ^ padicValInt 2 r) :=
    (Int.mul_ediv_cancel' (two_pow_val_dvd r)).symm
  have hd : ((2 : ℕ) : ℤ) ^ (padicValInt 2 r + 1) ∣ r := ⟨s, by
    push_cast
    calc r = 2 ^ padicValInt 2 r * (r / 2 ^ padicValInt 2 r) := hr'
      _ = 2 ^ (padicValInt 2 r + 1) * s := by rw [hs]; ring⟩
  rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) _ r).1 hd with h0 | h0
  · exact hr h0
  · omega

lemma div_pow_add_mul (a r j : ℤ) :
    (a + j * r) / 2 ^ padicValInt 2 r = a / 2 ^ padicValInt 2 r + j * (r / 2 ^ padicValInt 2 r) := by
  have h : (2 : ℤ) ^ padicValInt 2 r ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : a + j * r = a + (j * (r / 2 ^ padicValInt 2 r)) * 2 ^ padicValInt 2 r := by
    rw [mul_assoc, Int.ediv_mul_cancel (two_pow_val_dvd r)]
  rw [e, Int.add_mul_ediv_right _ _ h]

lemma dvd_of_le_val {d : ℤ} {n : ℕ} (h : n ≤ padicValInt 2 d) : (2 : ℤ) ^ n ∣ d :=
  (pow_dvd_pow 2 h).trans (two_pow_val_dvd d)

lemma le_val_of_dvd {d : ℤ} (hd : d ≠ 0) {n : ℕ} (h : (2 : ℤ) ^ n ∣ d) : n ≤ padicValInt 2 d := by
  have h' : ((2 : ℕ) : ℤ) ^ n ∣ d := by exact_mod_cast h
  rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) n d).1 h' with h0 | h0
  · exact absurd h0 hd
  · exact h0

lemma digit_eq_of_dvd {x y : ℤ} {j : ℕ} (h : (2 : ℤ) ^ (j + 1) ∣ y - x) :
    x / 2 ^ j % 2 = y / 2 ^ j % 2 := by
  obtain ⟨t, ht⟩ := h
  have hy : y = x + (2 * t) * 2 ^ j := by rw [pow_succ] at ht; linarith
  have h0 : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hy, Int.add_mul_ediv_right _ _ h0]
  omega

lemma digit_ne {x y : ℤ} (hne : x ≠ y) :
    (y / 2 ^ padicValInt 2 (y - x) % 2 = 1 ↔ ¬ x / 2 ^ padicValInt 2 (y - x) % 2 = 1) := by
  have hr : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hq := odd_part (y - x) hr
  have hy := div_pow_add_mul x (y - x) 1
  rw [show x + 1 * (y - x) = y by ring, one_mul] at hy
  rw [hy]
  omega

lemma padicValInt_sub_comm (x y : ℤ) : padicValInt 2 (x - y) = padicValInt 2 (y - x) := by
  rw [padicValInt, padicValInt, ← Int.natAbs_neg, neg_sub]

lemma emod_eq_of_dvd {x y : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ y - x) : x % 2 ^ k = y % 2 ^ k :=
  (Int.modEq_iff_dvd.2 h)

/-- bit flip at the difference valuation, as `bitOne`. -/
lemma bit_ne {x y : ℤ} (hne : x ≠ y) :
    (bitOne y (padicValInt 2 (y - x)) ↔ ¬ bitOne x (padicValInt 2 (y - x))) := digit_ne hne

lemma treeLt_step (θ : ℕ → ℤ → Bool) {a r : ℤ} (hr : r ≠ 0) (j : ℤ) :
    treeLt θ (a + j * r) (a + (j + 1) * r) ↔
      ((a / 2 ^ padicValInt 2 r + j * (r / 2 ^ padicValInt 2 r)) % 2 = 1 ↔
        θ (padicValInt 2 r) (a % 2 ^ padicValInt 2 r) = true) := by
  have hdiff : a + (j + 1) * r - (a + j * r) = r := by ring
  have hm : (a + j * r) % 2 ^ padicValInt 2 r = a % 2 ^ padicValInt 2 r :=
    (emod_eq_of_dvd (by rw [show a + j * r - a = j * r by ring]; exact
      (two_pow_val_dvd r).mul_left j)).symm
  unfold treeLt bitOne
  rw [hdiff, div_pow_add_mul, hm]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by intro h'; apply hr; linarith, h⟩

lemma parity_alt {A q : ℤ} (hq : q % 2 = 1) (j : ℤ) :
    ((A + (j + 1) * q) % 2 = 1 ↔ ¬ (A + j * q) % 2 = 1) := by
  have : A + (j + 1) * q = (A + j * q) + q := by ring
  rw [this]; omega

theorem treeLt_no3AP (θ : ℕ → ℤ → Bool) : No3AP (treeLt θ) := by
  intro a r hr ⟨h1, h2⟩
  have e1 := (treeLt_step θ (a := a) hr 0).1 (by simpa using h1)
  have e2 := (treeLt_step θ (a := a) hr 1).1 (by
    have : a + 1 * r = a + r := by ring
    have h' : a + (1 + 1) * r = a + 2 * r := by ring
    rw [this, h']; exact h2)
  have hq1 := odd_part r hr
  have := parity_alt (A := a / 2 ^ padicValInt 2 r) hq1 0
  simp only [zero_add, one_mul, zero_mul, add_zero] at this e1 e2
  tauto

theorem treeLt_star (θ : ℕ → ℤ → Bool) : Star (treeLt θ) := by
  intro a r hr
  have h0 := treeLt_step θ (a := a) hr 0
  have h2 := treeLt_step θ (a := a) hr 2
  simp only [zero_mul, add_zero, zero_add, one_mul] at h0
  have e2 : a + (2 + 1) * r = a + 3 * r := by ring
  rw [e2] at h2
  rw [h0, h2]
  have : (a / 2 ^ padicValInt 2 r + 2 * (r / 2 ^ padicValInt 2 r)) % 2 =
      (a / 2 ^ padicValInt 2 r) % 2 := by omega
  rw [this]

theorem treeLt_trans (θ : ℕ → ℤ → Bool) {x y z : ℤ} (h1 : treeLt θ x y) (h2 : treeLt θ y z) :
    treeLt θ x z := by
  obtain ⟨hxy, c1⟩ := h1
  obtain ⟨hyz, c2⟩ := h2
  have d1 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have d2 : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
  set k1 := padicValInt 2 (y - x) with hk1
  set k2 := padicValInt 2 (z - y) with hk2
  have nd1 : ¬ (2 : ℤ) ^ (k1 + 1) ∣ y - x := fun h => by
    have := le_val_of_dvd d1 h; omega
  have nd2 : ¬ (2 : ℤ) ^ (k2 + 1) ∣ z - y := fun h => by
    have := le_val_of_dvd d2 h; omega
  have e : z - x = (y - x) + (z - y) := by ring
  rcases lt_trichotomy k1 k2 with hlt | heq | hgt
  · have hd2 : (2 : ℤ) ^ (k1 + 1) ∣ z - y := dvd_of_le_val (by omega)
    have hd1 : (2 : ℤ) ^ k1 ∣ y - x := two_pow_val_dvd _
    have hd2' : (2 : ℤ) ^ k1 ∣ z - y := (pow_dvd_pow 2 (Nat.le_succ k1)).trans hd2
    have hxz : z - x ≠ 0 := by
      intro h0; apply nd1
      have : y - x = -(z - y) := by linarith
      rw [this]; exact (dvd_neg).2 hd2
    have hk3 : padicValInt 2 (z - x) = k1 := by
      apply le_antisymm
      · by_contra hc
        apply nd1
        have := dvd_of_le_val (d := z - x) (n := k1 + 1) (by omega)
        have : y - x = (z - x) - (z - y) := by ring
        rw [this]; exact dvd_sub ‹_› hd2
      · exact le_val_of_dvd hxz (by rw [e]; exact dvd_add hd1 hd2')
    refine ⟨fun h => hxz (by rw [h]; ring), ?_⟩
    rw [hk3]; exact c1
  · exfalso
    have dn := bit_ne hxy
    rw [← hk1] at dn
    rw [← heq] at c2
    have hm : x % 2 ^ k1 = y % 2 ^ k1 := emod_eq_of_dvd (two_pow_val_dvd _)
    rw [hm] at c1
    tauto
  · have hd1 : (2 : ℤ) ^ (k2 + 1) ∣ y - x := dvd_of_le_val (by omega)
    have hd2 : (2 : ℤ) ^ k2 ∣ z - y := two_pow_val_dvd _
    have hd1' : (2 : ℤ) ^ k2 ∣ y - x := (pow_dvd_pow 2 (Nat.le_succ k2)).trans hd1
    have hxz : z - x ≠ 0 := by
      intro h0; apply nd2
      have : z - y = -(y - x) := by linarith
      rw [this]; exact (dvd_neg).2 hd1
    have hk3 : padicValInt 2 (z - x) = k2 := by
      apply le_antisymm
      · by_contra hc
        apply nd2
        have := dvd_of_le_val (d := z - x) (n := k2 + 1) (by omega)
        have : z - y = (z - x) - (y - x) := by ring
        rw [this]; exact dvd_sub ‹_› hd1
      · exact le_val_of_dvd hxz (by rw [e]; exact dvd_add hd1' hd2)
    refine ⟨fun h => hxz (by rw [h]; ring), ?_⟩
    have hm : x % 2 ^ k2 = y % 2 ^ k2 := emod_eq_of_dvd hd1'
    unfold bitOne at c2 ⊢
    rw [hk3, hm, digit_eq_of_dvd hd1]; exact c2

theorem treeLt_total (θ : ℕ → ℤ → Bool) {x y : ℤ} (hne : x ≠ y) :
    treeLt θ x y ∨ treeLt θ y x := by
  by_cases h : (bitOne x (padicValInt 2 (y - x)) ↔
      θ (padicValInt 2 (y - x)) (x % 2 ^ padicValInt 2 (y - x)) = true)
  · exact Or.inl ⟨hne, h⟩
  · right
    refine ⟨Ne.symm hne, ?_⟩
    rw [padicValInt_sub_comm]
    have dn := bit_ne hne
    have hm : x % 2 ^ padicValInt 2 (y - x) = y % 2 ^ padicValInt 2 (y - x) :=
      emod_eq_of_dvd (two_pow_val_dvd _)
    rw [← hm]
    tauto

end E195Tree

namespace Erdos195
open E195Tree

theorem treeLt_isStrictTotalOrder (θ : ℕ → ℤ → Bool) : IsStrictTotalOrder ℤ (treeLt θ) where
  trichotomous a b h1 h2 := by
    by_contra hne
    rcases treeLt_total θ hne with h | h
    · exact h1 h
    · exact h2 h
  irrefl a h := h.1 rfl
  trans a b c h1 h2 := treeLt_trans θ h1 h2

/-- **Tree orders (Astra tree Thm 1).** -/
theorem treeLt_order_props (θ : ℕ → ℤ → Bool) :
    IsStrictTotalOrder ℤ (treeLt θ) ∧ No3AP (treeLt θ) ∧ Star (treeLt θ) :=
  ⟨treeLt_isStrictTotalOrder θ, treeLt_no3AP θ, treeLt_star θ⟩

/-- Ordinary ε-orders are the tree orders with node-independent witness. -/
theorem treeLt_const_eq_epsLt (ε : ℕ → Bool) : treeLt (fun k _ => ε k) = epsLt ε := rfl

end Erdos195

namespace E195Tree
open Erdos195

def SafeConds (R : ℤ → ℤ → Prop) (P : List ℤ) : Prop :=
  (∀ a r : ℤ, r ≠ 0 → a ∈ P → a + r ∈ P → a + 2 * r ∈ P →
      P.idxOf a < P.idxOf (a + r) → P.idxOf (a + r) < P.idxOf (a + 2 * r) →
      a + 3 * r ∈ P ∧ ¬ P.idxOf (a + 2 * r) < P.idxOf (a + 3 * r)) ∧
  (∀ a r : ℤ, r ≠ 0 → a ∈ P → a + r ∈ P → P.idxOf a < P.idxOf (a + r) → R a (a + r) →
      a + 2 * r ∈ P ∨ a + 3 * r ∈ P)

theorem safe_iff_conds {R : ℤ → ℤ → Prop} (hA : No3AP R) (hB : Star R) (P : List ℤ) :
    Safe R P ↔ SafeConds R P := by
  constructor
  · intro hS
    refine ⟨fun a r hr h0 h1 h2 i01 i12 => ?_, fun a r hr h0 h1 i01 hR => ?_⟩
    · by_cases h3 : a + 3 * r ∈ P
      · refine ⟨h3, fun i23 => hS a r hr ⟨Or.inl ⟨h0, h1, i01⟩, Or.inl ⟨h1, h2, i12⟩,
          Or.inl ⟨h2, h3, i23⟩⟩⟩
      · exact absurd ⟨Or.inl ⟨h0, h1, i01⟩, Or.inl ⟨h1, h2, i12⟩, Or.inr (Or.inl ⟨h2, h3⟩)⟩
          (hS a r hr)
    · by_contra hc
      push Not at hc
      exact hS a r hr ⟨Or.inl ⟨h0, h1, i01⟩, Or.inr (Or.inl ⟨h1, hc.1⟩),
        Or.inr (Or.inr ⟨hc.1, hc.2, (hB a r hr).1 hR⟩)⟩
  · rintro ⟨hi, hii⟩ a r hr ⟨c1, c2, c3⟩
    have e2 : a + r + r = a + 2 * r := by ring
    have e3 : a + r + 2 * r = a + 3 * r := by ring
    have hA' : ¬ (R (a + r) (a + 2 * r) ∧ R (a + 2 * r) (a + 3 * r)) := by
      have := hA (a + r) r hr; rw [e2, e3] at this; exact this
    rcases c1 with ⟨h0, h1, i01⟩ | ⟨h0, h1⟩ | ⟨h0, h1, R01⟩
    · rcases c2 with ⟨-, h2, i12⟩ | ⟨-, h2⟩ | ⟨h1', -⟩
      · obtain ⟨h3, n23⟩ := hi a r hr h0 h1 h2 i01 i12
        rcases c3 with ⟨-, -, i23⟩ | ⟨-, h3'⟩ | ⟨h2', -⟩
        · exact n23 i23
        · exact h3' h3
        · exact h2' h2
      · rcases c3 with ⟨h2', -⟩ | ⟨h2', -⟩ | ⟨-, h3, R23⟩
        · exact h2 h2'
        · exact h2 h2'
        · rcases hii a r hr h0 h1 i01 ((hB a r hr).2 R23) with h | h
          · exact h2 h
          · exact h3 h
      · exact h1' h1
    · rcases c2 with ⟨h1', -⟩ | ⟨h1', -⟩ | ⟨-, h2, R12⟩
      · exact h1 h1'
      · exact h1 h1'
      · rcases c3 with ⟨h2', -⟩ | ⟨h2', -⟩ | ⟨-, -, R23⟩
        · exact h2 h2'
        · exact h2 h2'
        · exact hA' ⟨R12, R23⟩
    · rcases c2 with ⟨h1', -⟩ | ⟨h1', -⟩ | ⟨-, -, R12⟩
      · exact h1 h1'
      · exact h1 h1'
      · exact hA a r hr ⟨R01, R12⟩

/-- In-order 3-AP condition. -/
def APC (Q : List ℤ) : Prop :=
  ∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q → Q.idxOf a < Q.idxOf b →
    Q.idxOf b < Q.idxOf (2 * b - a) →
    3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)

lemma idx_ne {Q : List ℤ} {x y : ℤ} (hx : x ∈ Q) (hne : x ≠ y) : Q.idxOf x ≠ Q.idxOf y := by
  intro h
  exact hne ((List.idxOf_inj hx).1 h)

lemma conds_iff (R : ℤ → ℤ → Prop) (Q : List ℤ) :
    SafeConds R Q ↔ APC Q ∧ (∀ a b : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
      2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q → ¬ R a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b ha hb hc i1 i2 => ?_, fun a b ha hb i1 n2 n3 hR => ?_⟩
    · have hr : b - a ≠ 0 := by
        intro h; have : b = a := by linarith
        subst this; exact lt_irrefl _ i1
      have e1 : a + (b - a) = b := by ring
      have e2 : a + 2 * (b - a) = 2 * b - a := by ring
      have e3 : a + 3 * (b - a) = 3 * b - 2 * a := by ring
      have := h1 a (b - a) hr ha (by rw [e1]; exact hb) (by rw [e2]; exact hc)
        (by rw [e1]; exact i1) (by rw [e1, e2]; exact i2)
      rw [e2, e3] at this
      refine ⟨this.1, ?_⟩
      have hne : 3 * b - 2 * a ≠ 2 * b - a := by intro h; apply hr; linarith
      have := idx_ne this.1 hne
      omega
    · have hr : b - a ≠ 0 := by
        intro h; have : b = a := by linarith
        subst this; exact lt_irrefl _ i1
      have e1 : a + (b - a) = b := by ring
      have e2 : a + 2 * (b - a) = 2 * b - a := by ring
      have e3 : a + 3 * (b - a) = 3 * b - 2 * a := by ring
      have := h2 a (b - a) hr ha (by rw [e1]; exact hb) (by rw [e1]; exact i1)
        (by rw [e1]; exact hR)
      rw [e2, e3] at this
      tauto
  · rintro ⟨h1, h2⟩
    refine ⟨fun a r hr h0 h1' h2' i01 i12 => ?_, fun a r hr h0 h1' i01 hR => ?_⟩
    · have e2 : 2 * (a + r) - a = a + 2 * r := by ring
      have e3 : 3 * (a + r) - 2 * a = a + 3 * r := by ring
      have := h1 a (a + r) h0 h1' (by rw [e2]; exact h2') i01 (by rw [e2]; exact i12)
      rw [e2, e3] at this
      exact ⟨this.1, by omega⟩
    · have e2 : 2 * (a + r) - a = a + 2 * r := by ring
      have e3 : 3 * (a + r) - 2 * a = a + 3 * r := by ring
      by_contra hc
      push Not at hc
      exact h2 a (a + r) h0 h1' i01 (by rw [e2]; exact hc.1) (by rw [e3]; exact hc.2) hR

lemma not_treeLt_iff (θ : ℕ → ℤ → Bool) {a b : ℤ} (hne : a ≠ b) :
    ¬ treeLt θ a b ↔ (θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true ↔
      bitOne b (padicValInt 2 (b - a))) := by
  have dn := bit_ne hne
  unfold treeLt
  constructor
  · intro h
    have : ¬ (bitOne a (padicValInt 2 (b - a)) ↔
        θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true) :=
      fun h' => h ⟨hne, h'⟩
    tauto
  · rintro h ⟨-, h'⟩
    tauto

lemma ne_of_idx {Q : List ℤ} {a b : ℤ} (h : Q.idxOf a < Q.idxOf b) : a ≠ b := by
  rintro rfl; exact lt_irrefl _ h

end E195Tree

namespace Erdos195
open E195Tree

/-- **Tree characterization (Astra tree Thm 2).** -/
theorem treeLt_safe_iff (θ : ℕ → ℤ → Bool) (Q : List ℤ) :
    Safe (treeLt θ) Q ↔
      (∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q → Q.idxOf a < Q.idxOf b →
          Q.idxOf b < Q.idxOf (2 * b - a) →
          3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)) ∧
      (∀ a b : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
          2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
          (θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true ↔
            bitOne b (padicValInt 2 (b - a)))) := by
  rw [safe_iff_conds (treeLt_no3AP θ) (treeLt_star θ), conds_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb i n2 n3 => (not_treeLt_iff θ (ne_of_idx i)).1 (h2 a b ha hb i n2 n3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb i n2 n3 => (not_treeLt_iff θ (ne_of_idx i)).2 (h2 a b ha hb i n2 n3)⟩

/-- **Safe for some tree witness iff no same-node conflict (Astra tree Thm 2, second part).** -/
theorem exists_treeLt_safe_iff (Q : List ℤ) :
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) Q) ↔
      (∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q → Q.idxOf a < Q.idxOf b →
          Q.idxOf b < Q.idxOf (2 * b - a) →
          3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)) ∧
      (∀ a b a' b' : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
          2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
          a' ∈ Q → b' ∈ Q → Q.idxOf a' < Q.idxOf b' →
          2 * b' - a' ∉ Q → 3 * b' - 2 * a' ∉ Q →
          padicValInt 2 (b - a) = padicValInt 2 (b' - a') →
          a % 2 ^ padicValInt 2 (b - a) = a' % 2 ^ padicValInt 2 (b - a) →
          (bitOne b (padicValInt 2 (b - a)) ↔ bitOne b' (padicValInt 2 (b - a)))) := by
  constructor
  · rintro ⟨θ, hS⟩
    obtain ⟨h1, h2⟩ := (treeLt_safe_iff θ Q).1 hS
    refine ⟨h1, fun a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hr => ?_⟩
    have c := h2 a b ha hb i n2 n3
    have c' := h2 a' b' ha' hb' i' n2' n3'
    rw [← hk] at c'
    rw [← hr] at c'
    exact c.symm.trans c'
  · rintro ⟨h1, h2⟩
    classical
    let θ : ℕ → ℤ → Bool := fun k r => decide (∃ a b : ℤ, a ∈ Q ∧ b ∈ Q ∧
      Q.idxOf a < Q.idxOf b ∧ 2 * b - a ∉ Q ∧ 3 * b - 2 * a ∉ Q ∧
      padicValInt 2 (b - a) = k ∧ a % 2 ^ k = r ∧ bitOne b k)
    refine ⟨θ, (treeLt_safe_iff θ Q).2 ⟨h1, fun a b ha hb i n2 n3 => ?_⟩⟩
    simp only [θ, decide_eq_true_eq]
    constructor
    · rintro ⟨a', b', ha', hb', i', n2', n3', hk, hr, hbit⟩
      have := h2 a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk.symm hr.symm
      exact this.2 hbit
    · intro hbit
      exact ⟨a, b, ha, hb, i, n2, n3, rfl, rfl, hbit⟩

end Erdos195

namespace E195Tree
open Erdos195

lemma par_dvd (x d : ℤ) (k : ℕ) (hd : (2 : ℤ) ^ k ∣ d) :
    ((x + d) / 2 ^ k % 2 = x / 2 ^ k % 2 ↔ (2 : ℤ) ^ (k + 1) ∣ d) := by
  obtain ⟨m, rfl⟩ := hd
  have h0 : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show x + 2 ^ k * m = x + m * 2 ^ k by ring, Int.add_mul_ediv_right _ _ h0, pow_succ,
    mul_dvd_mul_iff_left h0]
  omega

/-- Same-level pairs with congruent first entries mod `2^k` force the same bit iff the first
entries are congruent mod `2^(k+1)`. -/
lemma conflict_iff {a b a' b' : ℤ} (hab : a ≠ b) (hab' : a' ≠ b')
    (hk : padicValInt 2 (b - a) = padicValInt 2 (b' - a'))
    (hd : (2 : ℤ) ^ padicValInt 2 (b - a) ∣ a' - a) :
    ((bitOne b (padicValInt 2 (b - a)) ↔ bitOne b' (padicValInt 2 (b - a))) ↔
      (2 : ℤ) ^ (padicValInt 2 (b - a) + 1) ∣ a' - a) := by
  have d1 := bit_ne hab
  have d2 := bit_ne hab'
  rw [← hk] at d2
  have p := par_dvd a (a' - a) _ hd
  rw [show a + (a' - a) = a' by ring] at p
  unfold bitOne at d1 d2 ⊢
  rw [← p]
  constructor
  · intro h; omega
  · intro h; omega

lemma exists_safe_of (Q : List ℤ) (h1 : APC Q)
    (h2 : ∀ a b a' b' : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
          2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
          a' ∈ Q → b' ∈ Q → Q.idxOf a' < Q.idxOf b' →
          2 * b' - a' ∉ Q → 3 * b' - 2 * a' ∉ Q →
          padicValInt 2 (b - a) = padicValInt 2 (b' - a') →
          (2 : ℤ) ^ padicValInt 2 (b - a) ∣ a' - a →
          (2 : ℤ) ^ (padicValInt 2 (b - a) + 1) ∣ a' - a) :
    ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) Q := by
  refine (exists_treeLt_safe_iff Q).2 ⟨h1, fun a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hr => ?_⟩
  have hd : (2 : ℤ) ^ padicValInt 2 (b - a) ∣ a' - a := Int.ModEq.dvd hr
  exact (conflict_iff (ne_of_idx i) (ne_of_idx i') hk hd).2
    (h2 a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hd)

lemma val_two_mul {x : ℤ} (hx : x ≠ 0) : padicValInt 2 (2 * x) = padicValInt 2 x + 1 := by
  rw [padicValInt.mul (by norm_num) hx]
  have : padicValInt 2 (2 : ℤ) = 1 := by
    rw [padicValInt]; simp
  omega

/-- Cross lemma: first entries `a,b`, a level different from `ν₂(b-a)`. -/
lemma cross {a b d : ℤ} {m : ℕ} (hab : a ≠ b) (hm : m ≠ padicValInt 2 (b - a))
    (hd : d = b - a ∨ d = a - b) (h : (2 : ℤ) ^ m ∣ d) : (2 : ℤ) ^ (m + 1) ∣ d := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h' : (2 : ℤ) ^ m ∣ b - a := by
    rcases hd with rfl | rfl
    · exact h
    · rw [show b - a = -(a - b) by ring]; exact (dvd_neg).2 h
  have hle := le_val_of_dvd hne h'
  have h2 : (2 : ℤ) ^ (m + 1) ∣ b - a := dvd_of_le_val (by omega)
  rcases hd with rfl | rfl
  · exact h2
  · rw [show a - b = -(b - a) by ring]; exact (dvd_neg).2 h2

end E195Tree

namespace E195Close
open Erdos195 E195Tree

abbrev lv (d : ℤ) := padicValInt 2 d

/-- Order the possible starting letters by priority. At each lower priority
we avoid the levels that could conflict with an earlier start. -/
def Allows (p q r x y : ℤ) : Prop :=
  x = p ∨
  (x = q ∧ lv (y-x) ≠ lv (q-p)) ∨
  (x = r ∧ lv (y-x) ≠ lv (r-p) ∧ lv (y-x) ≠ lv (r-q))

lemma aligned {p q r x y u v : ℤ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (e : Allows p q r x y) (f : Allows p q r u v)
    (h : lv (y-x) = lv (v-u)) (hd : (2:ℤ) ^ lv (y-x) ∣ u-x) :
    (2:ℤ) ^ (lv (y-x)+1) ∣ u-x := by
  rcases e with rfl | ⟨rfl, ey⟩ | ⟨rfl, ey, ey'⟩ <;>
    rcases f with e | ⟨e, ev⟩ | ⟨e, ev, ev'⟩ <;> subst u
  · simp
  · exact cross hpq (by rw [h]; exact ev) (.inl rfl) hd
  · exact cross hpr (by rw [h]; exact ev) (.inl rfl) hd
  · exact cross hpq ey (.inr rfl) hd
  · simp
  · exact cross hqr (by rw [h]; exact ev') (.inl rfl) hd
  · exact cross hpr ey (.inr rfl) hd
  · exact cross hqr ey' (.inr rfl) hd
  · simp

def Permit (A : List ℤ) (p q r x y : ℤ) : Prop :=
  2*y-x ∈ A ∨ 3*y-2*x ∈ A ∨ Allows p q r x y

lemma in_order {R : ℤ → ℤ → Prop} {Q : List ℤ} (h : Q.Pairwise R)
    {x y : ℤ} (hx : x ∈ Q) (hy : y ∈ Q) (hi : Q.idxOf x < Q.idxOf y) : R x y := by
  induction Q with
  | nil => simp at hx
  | cons a Q ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    by_cases he : y = a
    · subst y
      simp at hi
    have hy' := (List.mem_cons.mp hy).resolve_left he
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha y hy'
    · by_cases hxa : x = a
      · subst x
        exact ha y hy'
      apply ih ht hx' hy'
      simpa [List.idxOf_cons, he, Ne.symm he, hxa, Ne.symm hxa] using hi

lemma safe_permit {A Q : List ℤ} {p q r : ℤ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : APC Q) (hs : A ⊆ Q) (hc : Q.Pairwise (Permit A p q r)) :
    ∃ θ, Safe (treeLt θ) Q := by
  have op (x y : ℤ) (hx : x ∈ Q) (hy : y ∈ Q) (hi : Q.idxOf x < Q.idxOf y)
      (ht : 2*y-x ∉ Q) (hw : 3*y-2*x ∉ Q) : Allows p q r x y :=
    ((in_order hc hx hy hi).resolve_left (fun he => ht (hs he))).resolve_left (fun he => hw (hs he))
  apply exists_safe_of Q h
  intro x y u v hx hy hi ht hw hu hv hj h2 h3 hk hd
  exact aligned hpq hpr hqr (op x y hx hy hi ht hw) (op u v hu hv hj h2 h3) hk hd

lemma safe45 {a b c w t p q r : ℤ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ap : APC [a,b,c,w] ∧ APC [a,b,c,w,t])
    (h : [a,b,c,w,t].Pairwise (Permit [a,b,c,w] p q r)) :
    (∃ θ, Safe (treeLt θ) [a,b,c,w]) ∧ (∃ θ, Safe (treeLt θ) [a,b,c,w,t]) := by
  have l : List.Sublist [a,b,c,w] [a,b,c,w,t] := List.sublist_append_left [a,b,c,w] [t]
  exact ⟨safe_permit hpq hpr hqr ap.1 (List.Subset.refl _) (h.sublist l),
    safe_permit hpq hpr hqr ap.2 l.subset h⟩
end E195Close

namespace E195Close
variable {A : List ℤ} {p q r y : ℤ}

lemma startFirst : Permit A p q r p y := .inr (.inr (.inl rfl))
lemma startSecond (h : lv (y-q) ≠ lv (q-p)) : Permit A p q r q y :=
  .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
lemma startLast (h : lv (y-r) ≠ lv (r-p)) (h' : lv (y-r) ≠ lv (r-q)) :
    Permit A p q r r y := .inr (.inr (.inr (.inr ⟨rfl,h,h'⟩)))
end E195Close

namespace E195Close
open Erdos195 E195Tree

lemma two {x : ℤ} (hx : x ≠ 0) : lv (2*x) = lv x + 1 :=
  val_two_mul hx

lemma three {x : ℤ} (hx : x ≠ 0) : lv (3*x) = lv x := by
  unfold lv
  rw [padicValInt.mul (by norm_num) hx]
  have h : padicValInt 2 (3:ℤ) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    norm_num
  rw [h,zero_add]

lemma no_extra {d : ℤ} (hd : d ≠ 0) : ¬ (2:ℤ)^(lv d+1) ∣ d := by
  intro h
  exact (Nat.not_succ_le_self (lv d)) (le_val_of_dvd hd h)

lemma shift {d e : ℤ} (hd : d ≠ 0) (h : (2:ℤ)^(lv d+1) ∣ e-d) : lv e = lv d := by
  have hne : ¬ (2:ℤ)^(lv d+1) ∣ e := by
    intro he
    apply no_extra hd
    simpa using dvd_sub he h
  have he : e ≠ 0 := fun z => hne (z.symm ▸ dvd_zero _)
  have hl : (2:ℤ)^(lv d) ∣ e-d := (pow_dvd_pow 2 (Nat.le_succ _)).trans h
  have hk : (2:ℤ)^(lv d) ∣ e := by
    simpa using dvd_add hl (two_pow_val_dvd d)
  exact le_antisymm (le_of_not_gt (fun g => hne (dvd_of_le_val g))) (le_val_of_dvd he hk)

lemma jump {x y z : ℤ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h : lv (y-x) = lv (z-y)) : lv (y-x) < lv (z-x) := by
  have h' : lv (y-x) = lv (y-z) := h.trans (padicValInt_sub_comm z y)
  have hd : (2:ℤ)^lv (y-x) ∣ z-x := by
    have hh : (2:ℤ)^lv (y-x) ∣ y-z := by rw [h']; exact two_pow_val_dvd _
    have t := dvd_sub (two_pow_val_dvd (y-x)) hh
    rw [show y-x-(y-z) = z-x by ring] at t
    exact t
  have h2 := (conflict_iff hxy hyz.symm h' hd).mp Iff.rfl
  exact le_val_of_dvd (sub_ne_zero.mpr hxz.symm) h2

lemma forced {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hS : ∃ θ, Safe (treeLt θ) [a,b,c]) (he : lv (b-a) = lv (c-b)) :
    a = 3*c-2*b := by
  have hba := sub_ne_zero.mpr hab.symm
  have h0 : c ≠ 2*b-a := by
    intro e
    obtain ⟨hP,_⟩ := (exists_treeLt_safe_iff _).mp hS
    have ia : [a,b,c].idxOf a = 0 := by simp
    have ib : [a,b,c].idxOf b = 1 := by simp [hab]
    have ic : [a,b,c].idxOf c = 2 := by simp [hac,hbc]
    have hm := (hP a b (by simp) (by simp) (by rw [← e]; simp)
      (by rw [ia,ib]; decide) (by rw [← e,ib,ic]; decide)).1
    simp at hm
    omega
  have h1 : c ≠ 3*b-2*a := by
    intro e
    rw [show c-b = 2*(b-a) by omega, two hba] at he
    omega
  have h2 : a ≠ 2*c-b := by
    intro e
    rw [show b-a = 2*(b-c) by omega, two (sub_ne_zero.mpr hbc), show lv (b-c) = lv (c-b) from padicValInt_sub_comm _ _] at he
    omega
  by_contra h3
  obtain ⟨_,co⟩ := (exists_treeLt_safe_iff _).mp hS
  have ia : [a,b,c].idxOf a = 0 := by simp
  have ib : [a,b,c].idxOf b = 1 := by simp [hab]
  have ic : [a,b,c].idxOf c = 2 := by simp [hac,hbc]
  have hd := two_pow_val_dvd (b-a)
  have hv := co a b b c (by simp) (by simp) (by rw [ia,ib]; decide)
    (by simp; omega) (by simp; omega) (by simp) (by simp) (by rw [ib,ic]; decide)
    (by simp; omega) (by simp; omega) he (emod_eq_of_dvd hd)
  exact no_extra hba ((conflict_iff hab hbc he hd).mp hv)
end E195Close

namespace E195Close
open Erdos195 E195Tree

lemma pairs_ok {P : ℤ → ℤ → Prop} {a b c w t : ℤ}
    (eab : P a b) (eac : P a c) (eaw : P a w) (eat : P a t)
    (ebc : P b c) (ebw : P b w) (ebt : P b t)
    (ecw : P c w) (ect : P c t) (ewt : P w t) :
    [a,b,c,w,t].Pairwise P := by
  simp [List.pairwise_cons, eab,eac,eaw,eat,ebc,ebw,ebt,ecw,ect,ewt]

/-- Basic 2-adic data for a proposed extension of the pair (x,y).
The third point z may be anywhere in the original word. -/
lemma close_diffs {x y z w t : ℤ} (hxy : x ≠ y) (hxz : x ≠ z) (_hyz : y ≠ z)
    (hw : w = 3*y-2*x) (ht : t = 2*y-x) (hzt : z ≠ t)
    (h : lv (y-x) < lv (z-x)) :
    lv (y-z) = lv (y-x) ∧ lv (w-z) = lv (y-x) ∧
    lv (t-z) ≠ lv (z-x) ∧ lv (w-y) = lv (y-x)+1 := by
  have hu := sub_ne_zero.mpr hxy.symm
  have ht' : t-x = 2*(y-x) := by omega
  have hw' : w-x = 3*(y-x) := by omega
  have hi : (2:ℤ)^(lv (y-x)+1) ∣ x-z := by
    rw [← neg_sub z x, dvd_neg]
    exact dvd_of_le_val h
  have hval : lv (w-x) = lv (y-x) := by rw [hw', three hu]
  refine ⟨shift hu ?_, Eq.trans (shift (show w-x ≠ 0 by omega) ?_) hval, ?_, ?_⟩
  · rw [show y-z-(y-x) = x-z by ring]
    exact hi
  · rw [hval,show w-z-(w-x) = x-z by ring]
    exact hi
  · intro h'
    have hh := jump hxz hzt (show x ≠ t by omega) h'.symm
    rw [ht',two hu] at hh
    omega
  · rw [show w-y = 2*(y-x) by omega,two hu]

lemma tight_diffs {x y z w t : ℤ} (hxy : x ≠ y) (hzx : z ≠ x)
    (hw : w = 3*y-2*x) (ht : t = 2*y-x)
    (h : lv (x-z) < lv (y-x)) :
    lv (y-z) = lv (x-z) ∧ lv (w-x) = lv (y-x) ∧
    lv (t-x) = lv (y-x)+1 ∧ lv (w-y) = lv (y-x)+1 ∧
    (∀ n : ℤ, x-z ≠ n*(y-x)) := by
  have hi : (2:ℤ)^(lv (x-z)+1) ∣ y-x := dvd_of_le_val h
  have hu := sub_ne_zero.mpr hxy.symm
  have hz := sub_ne_zero.mpr hzx.symm
  refine ⟨shift hz ?_,?_,?_,?_,?_⟩
  · rw [show y-z-(x-z) = y-x by ring]
    exact hi
  · rw [show w-x = 3*(y-x) by omega,three hu]
  · rw [show t-x = 2*(y-x) by omega,two hu]
  · rw [show w-y = 2*(y-x) by omega,two hu]
  · intro n he
    apply no_extra hz
    exact he.symm ▸ hi.mul_left n

end E195Close


namespace E195Close

def AP (Q : List ℤ) : Prop :=
  ∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q →
    Q.idxOf a < Q.idxOf b → Q.idxOf b < Q.idxOf (2 * b - a) →
    3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)

private def ApEarlier (Q : List ℤ) (x y : ℤ) : Prop :=
  x ∈ Q ∧ y ∈ Q ∧ Q.idxOf x < Q.idxOf y

private theorem apIdxOld (Q : List ℤ) (t x : ℤ) (hx : x ∈ Q) :
    (Q ++ [t]).idxOf x = Q.idxOf x ∧ Q.idxOf x < Q.length := by
  induction Q with
  | nil => simp at hx
  | cons a Q ih =>
    by_cases e : x = a
    · subst x
      simp
    · have h := ih ((List.mem_cons.mp hx).resolve_left e)
      simp [Ne.symm e, h.1, h.2]

private theorem apIdxLast (Q : List ℤ) (t : ℤ) (ht : t ∉ Q) :
    (Q ++ [t]).idxOf t = Q.length := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    simp only [List.mem_cons, not_or] at ht
    simp [Ne.symm ht.1, ih ht.2]

private theorem apEarlierLast (Q : List ℤ) (t : ℤ) (ht : t ∉ Q)
    {x y : ℤ} (h : ApEarlier (Q ++ [t]) x y) :
    ApEarlier Q x y ∨ (x ∈ Q ∧ y = t) := by
  obtain ⟨hx,hy,hlt⟩ := h
  simp only [List.mem_append, List.mem_singleton] at hx hy
  rcases hx with hx | rfl
  · rcases hy with hy | rfl
    · rw [(apIdxOld Q t x hx).1, (apIdxOld Q t y hy).1] at hlt
      exact Or.inl ⟨hx,hy,hlt⟩
    · exact Or.inr ⟨hx,rfl⟩
  · rcases hy with hy | rfl
    · rw [apIdxLast Q x ht, (apIdxOld Q x y hy).1] at hlt
      exact False.elim ((Nat.lt_asymm hlt) (apIdxOld Q x y hy).2)
    · exact False.elim ((Nat.lt_irrefl _) hlt)

private theorem apNext (Q : List ℤ) (t : ℤ) (ht : t ∉ Q) (hq : AP Q)
    (step : ∀ x y : ℤ, ApEarlier Q x y → t = 2 * y - x → 3 * y - 2 * x ∈ Q) :
    AP (Q ++ [t]) := by
  intro x y hx hy hz hxy hyz
  have e := apEarlierLast Q t ht (x := y) (y := 2 * y - x) ⟨hy,hz,hyz⟩
  have old : y ∈ Q := e.elim (fun h => h.1) (fun h => h.1)
  have p : ApEarlier Q x y :=
    (apEarlierLast Q t ht (x := x) (y := y) ⟨hx,hy,hxy⟩).resolve_right
      (fun h => ht (h.2 ▸ old))
  rcases e with ⟨_,hz',hyz'⟩ | ⟨_,he⟩
  · obtain ⟨hu,hl⟩ := hq x y p.1 old hz' p.2.2 hyz'
    refine ⟨List.mem_append.mpr (.inl hu), ?_⟩
    rw [(apIdxOld Q t _ hu).1, (apIdxOld Q t _ hz').1]
    exact hl
  · have hu := step x y p he.symm
    refine ⟨List.mem_append.mpr (.inl hu), ?_⟩
    rw [he, apIdxLast Q t ht, (apIdxOld Q t _ hu).1]
    exact (apIdxOld Q t _ hu).2

private theorem apEarlierOne {a x y : ℤ} (h : ApEarlier [a] x y) : False := by
  obtain ⟨hx,hy,hlt⟩ := h
  simp only [List.mem_singleton] at hx hy
  rw [hx,hy] at hlt
  exact (Nat.lt_irrefl _) hlt

private theorem apEarlierTwo {a b x y : ℤ} (hb : b ∉ [a])
    (h : ApEarlier [a,b] x y) : x = a ∧ y = b := by
  obtain ⟨hx,hy⟩ := (apEarlierLast [a] b hb h).resolve_left apEarlierOne
  exact ⟨List.mem_singleton.mp hx,hy⟩

private theorem apEarlierThree {a b c x y : ℤ} (hb : b ∉ [a]) (hc : c ∉ [a,b])
    (h : ApEarlier [a,b,c] x y) :
    (x = a ∧ y = b) ∨ (x = a ∧ y = c) ∨ (x = b ∧ y = c) := by
  rcases apEarlierLast [a,b] c hc h with h' | ⟨hx,hy⟩
  · exact Or.inl (apEarlierTwo hb h')
  · simp at hx
    exact Or.inr (hx.imp (fun he => ⟨he,hy⟩) (fun he => ⟨he,hy⟩))

theorem ap45 {a b c w t : ℤ} (nd : [a,b,c,w,t].Nodup)
    (h0 : c ≠ 2*b-a) (h1 : w ≠ 2*b-a) (h2 : w ≠ 2*c-a) (h3 : w ≠ 2*c-b)
    (h4 : t ≠ 2*b-a ∨ w = 3*b-2*a) (h5 : t ≠ 2*c-a ∨ w = 3*c-2*a)
    (h6 : t ≠ 2*c-b ∨ w = 3*c-2*b)
    (h7 : t ≠ 2*w-a) (h8 : t = 2*w-b → 3*w-2*b = c) (h9 : t ≠ 2*w-c) :
    AP [a,b,c,w] ∧ AP [a,b,c,w,t] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨ab,ac,aw,at'⟩,⟨bc,bw,bt⟩,⟨cw,ct⟩,wt,_⟩ := nd
  have hb : b ∉ [a] := by simp [Ne.symm ab]
  have hc : c ∉ [a,b] := by simp [Ne.symm ac, Ne.symm bc]
  have hw : w ∉ [a,b,c] := by simp [Ne.symm aw, Ne.symm bw, Ne.symm cw]
  have ht : t ∉ [a,b,c,w] := by simp [Ne.symm at', Ne.symm bt, Ne.symm ct, Ne.symm wt]
  have p1 : AP [a] := by
    intro x y hx hy _ hxy
    exact False.elim (apEarlierOne (x := x) (y := y) (a := a) ⟨hx,hy,hxy⟩)
  have p2 : AP [a,b] := apNext [a] b hb p1 (by
    intro x y h
    exact False.elim (apEarlierOne h))
  have p3 : AP [a,b,c] := apNext [a,b] c hc p2 (by
    intro x y h he
    obtain ⟨rfl,rfl⟩ := apEarlierTwo hb h
    exact False.elim (h0 he))
  have p4 : AP [a,b,c,w] := apNext [a,b,c] w hw p3 (by
    intro x y h he
    rcases apEarlierThree hb hc h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (h1 he)
    · exact False.elim (h2 he)
    · exact False.elim (h3 he))
  refine ⟨p4, apNext [a,b,c,w] t ht p4 ?_⟩
  intro x y h he
  rcases apEarlierLast [a,b,c] w hw h with h' | ⟨hx,rfl⟩
  · have z : w = 3*y-2*x := by
      rcases apEarlierThree hb hc h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h4.resolve_left (fun hne => hne he)
      · exact h5.resolve_left (fun hne => hne he)
      · exact h6.resolve_left (fun hne => hne he)
    rw [← z]
    simp
  · simp at hx
    rcases hx with rfl | rfl | rfl
    · exact False.elim (h7 he)
    · rw [h8 he]; simp
    · exact False.elim (h9 he)

end E195Close

namespace E195Close
open Erdos195 E195Tree

def Works (a b c x y : ℤ) : Prop :=
    x ∈ ([a,b,c] : List ℤ) ∧ y ∈ ([a,b,c] : List ℤ) ∧
    [a,b,c].idxOf x < [a,b,c].idxOf y ∧
    2*y-x ∉ [a,b,c] ∧ 3*y-2*x ∉ [a,b,c] ∧
    (∃ θ, Safe (treeLt θ) [a,b,c,3*y-2*x]) ∧
    (∃ θ, Safe (treeLt θ) [a,b,c,3*y-2*x,2*y-x])

/-- The last two letters are closer in the 2-adic metric. -/
lemma caseBC {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : lv (b-a) < lv (c-b)) : Works a b c b c := by
  let w := 3*c-2*b
  let t := 2*c-b
  have hw : w = 3*c-2*b := rfl
  have ht : t = 2*c-b := rfl
  obtain ⟨hc,hw1,ht1,hw2,hn⟩ := tight_diffs hbc hab hw ht h
  have n1 := hn 1
  have n2 := hn 2
  have n3 := hn 3
  have n4 := hn (-4)
  have n5 := hn (-3)
  have n6 := hn (-2)
  have nd : [a,b,c,w,t].Nodup := by simp; omega
  have ap := ap45 nd (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (Or.inr hw) (by omega) (by omega) (by omega)
  refine ⟨by simp, by simp, by simp [hab,hac,hbc], ?_, ?_, ?_⟩
  · change t ∉ [a,b,c]
    simp
    omega
  · change w ∉ [a,b,c]
    simp
    omega
  apply safe45 hab hac hbc ap
  refine pairs_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact startFirst
  · exact startFirst
  · exact startFirst
  · exact startFirst
  · exact startSecond (by omega)
  · exact startSecond (by omega)
  · exact startSecond (by omega)
  · exact startLast (by omega) (by omega)
  · exact .inl (by simp; omega)
  · exact .inl (by simp; omega)

/-- The first two letters are closer, and the second is not the third term
of the progression from the first to the last. -/
lemma caseAB {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : lv (c-b) < lv (b-a)) (hm : b ≠ 2*c-a) : Works a b c a c := by
  let w := 3*c-2*a
  let t := 2*c-a
  have hw : w = 3*c-2*a := rfl
  have ht : t = 2*c-a := rfl
  have hca : lv (c-a) = lv (c-b) := by
    apply shift (sub_ne_zero.mpr hbc.symm)
    rw [show c-a-(c-b) = b-a by ring]
    exact dvd_of_le_val h
  have hlt := hca.trans_lt h
  obtain ⟨_,hw1,ht1,hw2⟩ := close_diffs hac hab hbc.symm hw ht hm hlt
  have hw0 : lv (w-a) = lv (c-a) := by
    rw [show w-a = 3*(c-a) by omega, three (sub_ne_zero.mpr hac.symm)]
  have wb : w ≠ b := by
    intro he
    rw [he] at hw0
    omega
  have n1 : c ≠ 2*b-a := by
    intro e
    have he : c-b = b-a := by omega
    rw [he] at h
    omega
  have n2 : w ≠ 2*b-a := by
    intro e
    rw [show w-b = b-a by omega] at hw1
    omega
  have n3 : w ≠ 2*c-b := by
    intro e
    have he : b-a = a-c := by omega
    rw [he,show lv (a-c) = lv (c-a) from padicValInt_sub_comm _ _] at hlt
    omega
  have nd : [a,b,c,w,t].Nodup := by simp; omega
  have ap := ap45 nd n1 n2 (by omega) n3
    (by omega) (Or.inr hw) (by omega) (by omega) (by omega) (by omega)
  refine ⟨by simp, by simp, by simp [hac,hbc], ?_, ?_, ?_⟩
  · change t ∉ [a,b,c]
    simp
    omega
  · change w ∉ [a,b,c]
    simp
    omega
  apply safe45 hab hac hbc ap
  refine pairs_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact startFirst
  · exact startFirst
  · exact startFirst
  · exact startFirst
  · exact startSecond (by omega)
  · exact startSecond (by omega)
  · exact startSecond ht1
  · exact startLast (by omega) (by omega)
  · exact .inl (by simp; omega)
  · exact .inl (by simp; omega)
end E195Close

namespace E195Close
open Erdos195 E195Tree

/-- The midpoint has already been listed. Use the first two letters instead. -/
lemma midpoint {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hm : b = 2*c-a) : Works a b c a b := by
  let w := 3*b-2*a
  let t := 2*b-a
  have hw : w = 3*b-2*a := rfl
  have ht : t = 2*b-a := rfl
  have h : lv (a-c) < lv (b-a) := by
    rw [show b-a = 2*(c-a) by omega,two (sub_ne_zero.mpr hac.symm),
      show lv (a-c) = lv (c-a) from padicValInt_sub_comm _ _]
    omega
  obtain ⟨hc,hw1,ht1,hw2,_⟩ := tight_diffs hab hac.symm hw ht h
  have nd : [a,b,c,w,t].Nodup := by simp; omega
  have ap := ap45 nd (by omega) (by omega) (by omega) (by omega)
    (Or.inr hw) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨by simp, by simp, by simp [hab], ?_, ?_, ?_⟩
  · change t ∉ [a,b,c]
    simp
    omega
  · change w ∉ [a,b,c]
    simp
    omega
  apply safe45 hac.symm hbc.symm hab ap
  refine pairs_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact startSecond (by omega)
  · exact .inl (by simp; omega)
  · exact startSecond (by omega)
  · exact startSecond (by omega)
  · exact .inl (by simp; omega)
  · exact startLast (by omega) (by omega)
  · exact .inl (by simp; omega)
  · exact startFirst
  · exact startFirst
  · exact .inl (by simp; omega)

/-- With equal successive levels, safety forces the first letter to be
the fourth term of the progression starting from the second and third. -/
lemma tied {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : lv (b-a) = lv (c-b)) (hm : a = 3*c-2*b) : Works a b c a b := by
  let w := 3*b-2*a
  let t := 2*b-a
  have hw : w = 3*b-2*a := rfl
  have ht : t = 2*b-a := rfl
  have hbc' : lv (b-c) = lv (c-b) := padicValInt_sub_comm _ _
  have h : lv (b-a) < lv (c-a) := by
    rw [show c-a = 2*(b-c) by omega, two (sub_ne_zero.mpr hbc),hbc']
    omega
  obtain ⟨_,hw1,ht1,hw2⟩ := close_diffs hab hac hbc hw ht (by omega) h
  have nd : [a,b,c,w,t].Nodup := by simp; omega
  have ap := ap45 nd (by omega) (by omega) (by omega) (by omega)
    (Or.inr hw) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨by simp, by simp, by simp [hab], ?_, ?_, ?_⟩
  · change t ∉ [a,b,c]
    simp
    omega
  · change w ∉ [a,b,c]
    simp
    omega
  apply safe45 hac hab hbc.symm ap
  refine pairs_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact startFirst
  · exact startFirst
  · exact startFirst
  · exact startFirst
  · exact .inr (.inl (by simp; omega))
  · exact startLast (by omega) (by omega)
  · exact .inl (by simp; omega)
  · exact startSecond (by omega)
  · exact startSecond ht1
  · exact .inl (by simp; omega)
end E195Close

open Erdos195 E195Close

theorem solution (a b c : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hS : ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) [a, b, c]) :
    ∃ x y : ℤ, x ∈ ([a, b, c] : List ℤ) ∧ y ∈ ([a, b, c] : List ℤ) ∧
      ([a, b, c] : List ℤ).idxOf x < ([a, b, c] : List ℤ).idxOf y ∧
      2 * y - x ∉ ([a, b, c] : List ℤ) ∧ 3 * y - 2 * x ∉ ([a, b, c] : List ℤ) ∧
      (∃ θ₁ : ℕ → ℤ → Bool, Safe (treeLt θ₁) ([a, b, c] ++ [3 * y - 2 * x])) ∧
      (∃ θ₂ : ℕ → ℤ → Bool, Safe (treeLt θ₂) ([a, b, c] ++ [3 * y - 2 * x, 2 * y - x])) := by
  rcases lt_trichotomy (lv (b-a)) (lv (c-b)) with h | h | h
  · exact ⟨b,c,caseBC hab hac hbc h⟩
  · exact ⟨a,b,tied hab hac hbc h (forced hab hac hbc hS h)⟩
  · by_cases hm : b = 2*c-a
    · exact ⟨a,b,midpoint hab hac hbc hm⟩
    · exact ⟨a,c,caseAB hab hac hbc h hm⟩
