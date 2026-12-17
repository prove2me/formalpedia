-- Prove2me | solution 1 for LocalDecodersFT.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:35:44.947144+00:00
-- url     : https://prove2.me/submissions/9c63245b-9770-4e9f-bf5f-4fd86e8cff5a

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA
import Theorems.hex_11.hex_05.Thm_LocalDecodersFT_lemma_4_5

namespace LocalDecodersFT
namespace T46
open RepState

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

open Classical

lemma run_succ (q : ℕ) (E : ℤ → ZMod 2) (t : ℕ) :
    repRun q E (t + 1) = repStep q t (repRun q E t) := by
  simp [repRun, repRunFrom]

lemma step_s (q t : ℕ) (st : RepState) (x : ℤ) :
    (repStep q t st).s x = st.s x + (if st.moves x then 1 else 0) +
      (if st.moves (x + 1) then 1 else 0) := by
  simp only [RepState.s, repStep]
  ring

lemma step_m (q t : ℕ) (st : RepState) (x : ℤ) (h : st.s x = 1 ∨ st.moves (x + 1) ∨
    (st.s x = 0 ∧ st.m x = true ∧ st.m (x - 1) = true)) : (repStep q t st).m x = true := by
  simp only [repStep, decide_eq_true_eq]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- a surviving defect is a defect at its next position -/
lemma survive_s (q t : ℕ) (st : RepState) (x : ℤ) (h : st.survives x) :
    (repStep q t st).s (st.next x) = 1 := by
  rcases h with ⟨hm, hns⟩ | ⟨⟨hs, hnm⟩, hnm1⟩
  · have hnext : st.next x = x - 1 := by simp [RepState.next, hm]
    rw [hnext, step_s, sub_add_cancel x (1 : ℤ), if_pos hm]
    by_cases hm1 : st.moves (x - 1)
    · rw [if_pos hm1, hm1.1]; rfl
    · rw [if_neg hm1]
      have : st.s (x - 1) = 0 := by
        rcases z2 (st.s (x - 1)) with h0 | h1
        · exact h0
        · exact absurd ⟨h1, hm1⟩ hns
      rw [this]; rfl
  · have hnext : st.next x = x := by simp [RepState.next, hnm]
    rw [hnext, step_s, if_neg hnm, if_neg hnm1, hs]; rfl

lemma wl_s (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ) (hX : IsRepWorldline (repRun q E) X T)
    (t : ℕ) (ht : t ≤ T) : (repRun q E t).s (X t) = 1 := by
  cases t with
  | zero => exact hX.1
  | succ t =>
    obtain ⟨hsv, hnx⟩ := hX.2 t (by omega)
    rw [hnx, run_succ]
    exact survive_s q t _ _ hsv

lemma wl_next (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ) (hX : IsRepWorldline (repRun q E) X T)
    (t : ℕ) (ht : t < T) : X (t + 1) = X t ∨ X (t + 1) = X t - 1 := by
  rw [(hX.2 t ht).2, RepState.next]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- the message at the worldline position at time `t ≥ 1` -/
lemma wl_m (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ) (hX : IsRepWorldline (repRun q E) X T)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : (repRun q E t).m (X t) = true := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨hsv, hnx⟩ := hX.2 t (by omega)
  rw [run_succ, hnx]
  apply step_m
  by_cases hm : (repRun q E t).moves (X t)
  · have : (repRun q E t).next (X t) = X t - 1 := by simp [RepState.next, hm]
    rw [this, sub_add_cancel (X t) (1 : ℤ)]
    exact Or.inr (Or.inl hm)
  · have : (repRun q E t).next (X t) = X t := by simp [RepState.next, hm]
    rw [this]
    exact Or.inl (wl_s q E X T hX t (by omega))

/-- every site swept by the worldline since time `t ≥ 1` carries a message -/
lemma interval (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t : ℕ) (ht1 : 1 ≤ t) :
    ∀ k : ℕ, t + k ≤ T → ∀ y, X (t + k) ≤ y → y ≤ X t → (repRun q E (t + k)).m y = true := by
  intro k
  induction k with
  | zero =>
    intro hT y hy1 hy2
    have : y = X t := le_antisymm hy2 (by simpa using hy1)
    subst this
    simpa using wl_m q E X T hX t ht1 (by simpa using hT)
  | succ k ih =>
    intro hT y hy1 hy2
    have hmove := wl_next q E X T hX (t + k) (by omega)
    rw [← add_assoc] at hy1 ⊢
    by_cases hyX : y = X (t + k + 1)
    · subst hyX
      exact wl_m q E X T hX (t + k + 1) (by omega) hT
    · have hge : X (t + k) ≤ y := by rcases hmove with h | h <;> omega
      have hm := ih (by omega) y hge hy2
      rw [run_succ]
      apply step_m
      by_cases hyk : y = X (t + k)
      · subst hyk
        exact Or.inl (wl_s q E X T hX (t + k) (by omega))
      · have hm1 := ih (by omega) (y - 1) (by omega) (by omega)
        rcases z2 ((repRun q E (t + k)).s y) with h0 | h1
        · exact Or.inr (Or.inr ⟨h0, hm, hm1⟩)
        · exact Or.inl h1

/-- message persistence along a worldline (Lemma 4.4) -/
lemma persist (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t t' : ℕ) (ht1 : 1 ≤ t) (htt' : t ≤ t')
    (ht'T : t' ≤ T) : (repRun q E t').m (X t) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t' = t + k := ⟨t' - t, by omega⟩
  have hle : ∀ j : ℕ, t + j ≤ T → X (t + j) ≤ X t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := wl_next q E X T hX (t + j) (by omega)
      have := ih (by omega)
      rw [← add_assoc]
      omega
  exact interval q E X T hX t ht1 k ht'T (X t) (hle k ht'T) le_rfl

/-! ### Backward construction of worldlines -/

/-- the predecessor of a defect at `p` after one step from `st` -/
noncomputable def pred (st : RepState) (p : ℤ) : ℤ := if st.moves (p + 1) then p + 1 else p

lemma pred_spec (q τ : ℕ) (st : RepState) (p : ℤ) (h : (repStep q τ st).s p = 1) :
    st.s (pred st p) = 1 ∧ st.survives (pred st p) ∧ st.next (pred st p) = p := by
  rw [step_s] at h
  unfold pred
  by_cases hm1 : st.moves (p + 1)
  · rw [if_pos hm1]
    refine ⟨hm1.1, Or.inl ⟨hm1, ?_⟩, ?_⟩
    · rintro ⟨hs, hnm⟩
      simp only [add_sub_cancel_right] at hs hnm
      rw [if_pos hm1, if_neg hnm, hs] at h
      exact absurd h (by decide)
    · simp [RepState.next, hm1]
  · rw [if_neg hm1] at h ⊢
    have hnm : ¬ st.moves p := by
      intro hm
      rw [if_pos hm, hm.1] at h
      exact absurd h (by decide)
    rw [if_neg hnm] at h
    have hs : st.s p = 1 := by simpa using h
    refine ⟨hs, Or.inr ⟨⟨hs, hnm⟩, hm1⟩, ?_⟩
    simp [RepState.next, hnm]

/-- `back q E t p k` is the position at time `t - k` of the worldline through `(p, t)` -/
noncomputable def back (q : ℕ) (E : ℤ → ZMod 2) (t : ℕ) (p : ℤ) : ℕ → ℤ
  | 0 => p
  | k + 1 => pred (repRun q E (t - (k + 1))) (back q E t p k)

lemma back_s (q : ℕ) (E : ℤ → ZMod 2) (t : ℕ) (p : ℤ) (hp : (repRun q E t).s p = 1) :
    ∀ k, k ≤ t → (repRun q E (t - k)).s (back q E t p k) = 1 := by
  intro k
  induction k with
  | zero => intro _; simpa [back] using hp
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have heq : t - k = (t - (k + 1)) + 1 := by omega
    rw [heq, run_succ] at h
    exact (pred_spec q _ _ _ h).1

/-- the worldline ending at the defect `p` at time `t` -/
noncomputable def wl (q : ℕ) (E : ℤ → ZMod 2) (t : ℕ) (p : ℤ) : ℕ → ℤ :=
  fun s => back q E t p (t - s)

lemma wl_is (q : ℕ) (E : ℤ → ZMod 2) (t : ℕ) (p : ℤ) (hp : (repRun q E t).s p = 1) :
    IsRepWorldline (repRun q E) (wl q E t p) t ∧ wl q E t p t = p := by
  refine ⟨⟨?_, ?_⟩, by simp [wl, back]⟩
  · have := back_s q E t p hp t le_rfl
    simpa [wl] using this
  · intro s hs
    have h1 := back_s q E t p hp (t - (s + 1)) (by omega)
    have heq : t - (t - (s + 1)) = s + 1 := by omega
    rw [heq, run_succ] at h1
    have hspec := pred_spec q s _ _ h1
    have hback : wl q E t p s = pred (repRun q E s) (wl q E t p (s + 1)) := by
      simp only [wl]
      have h2 : t - s = (t - (s + 1)) + 1 := by omega
      rw [h2, back]
      rw [show t - (t - (s + 1) + 1) = s by omega]
    rw [hback]
    exact ⟨hspec.2.1, hspec.2.2.symm⟩

/-! ### Support invariants -/

lemma run_E (q : ℕ) (E : ℤ → ZMod 2) : ∀ t, (repRun q E t).E = E := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ]; exact ih

lemma inv (q : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi) :
    ∀ t, (∀ y, (repRun q (finIndicator E) t).e y ≠ 0 → lo ≤ y ∧ y ≤ hi) ∧
      (∀ y, (repRun q (finIndicator E) t).s y ≠ 0 → lo - 1 ≤ y ∧ y ≤ hi) ∧
      (∀ y, (repRun q (finIndicator E) t).m y = true → lo - 1 ≤ y) := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      exact absurd rfl hy
    · intro y hy
      by_cases h1 : y ∈ E
      · have := hE y h1
        constructor <;> omega
      · by_cases h2 : y + 1 ∈ E
        · have := hE (y + 1) h2
          constructor <;> omega
        · exfalso
          apply hy
          simp [repRun, repRunFrom, RepState.init, RepState.s, finIndicator, h1, h2]
    · intro y hy
      exact absurd hy (by simp [repRun, repRunFrom, RepState.init])
  | succ t ih =>
    obtain ⟨ie, is, im⟩ := ih
    rw [run_succ]
    set st := repRun q (finIndicator E) t with hst
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      by_cases hm : st.moves y
      · have h1 := is y (by rw [hm.1]; decide)
        have h2 := im (y - 1) hm.2
        constructor <;> omega
      · have : (repStep q t st).e y = st.e y := by
          simp only [repStep, if_neg hm, add_zero]
        rw [this] at hy
        exact ie y hy
    · intro y hy
      rw [step_s] at hy
      by_cases hs : st.s y = 0
      · have hnm : ¬ st.moves y := fun hm => by rw [hm.1] at hs; exact absurd hs (by decide)
        rw [hs, if_neg hnm] at hy
        by_cases hm1 : st.moves (y + 1)
        · have h1 := is (y + 1) (by rw [hm1.1]; decide)
          have h2 := im y (by simpa using hm1.2)
          constructor <;> omega
        · rw [if_neg hm1] at hy
          exact absurd (by simp) hy
      · exact is y hs
    · intro y hy
      simp only [repStep, decide_eq_true_eq] at hy
      rcases hy with h | h | h | h
      · exact (is y (by rw [h]; decide)).1
      · have := im (y + 1 - 1) h.2
        simpa using this
      · have := im (y - 1) h.2.2.2
        omega
      · exact im y h.2.1

/-- a defect is never alone: the number of defects is even -/
lemma parity (q : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi) (t : ℕ) (y : ℤ)
    (hy : (repRun q (finIndicator E) t).s y = 1) :
    ∃ y', y' ≠ y ∧ (repRun q (finIndicator E) t).s y' = 1 := by
  by_contra hcon
  push Not at hcon
  set st := repRun q (finIndicator E) t with hst
  have hinv := (inv q E lo hi hE t).1
  set u : ℤ → ZMod 2 := fun z => st.E z + st.e z with hu
  have hsu : ∀ z, st.s z = u z + u (z + 1) := fun z => rfl
  have hu0 : ∀ z, (z < lo ∨ hi < z) → u z = 0 := by
    intro z hz
    have hE' : st.E z = 0 := by
      rw [hst, run_E]
      simp only [finIndicator]
      rw [if_neg]
      intro hzE
      have := hE z hzE
      omega
    have he : st.e z = 0 := by
      by_contra hne
      have := hinv z hne
      omega
    simp [hu, hE', he]
  have hstep : ∀ z, z ≠ y → u z = u (z + 1) := by
    intro z hz
    have h0 : st.s z = 0 := by
      rcases z2 (st.s z) with h | h
      · exact h
      · exact absurd h (hcon z hz)
    rw [hsu] at h0
    rcases z2 (u z) with h1 | h1 <;> rcases z2 (u (z + 1)) with h2 | h2 <;> rw [h1, h2] at h0 ⊢
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  have hleft : ∀ k : ℕ, u (y - k) = u y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := hstep (y - ((k + 1 : ℕ) : ℤ)) (by omega)
      rw [this]
      congr 1
      push_cast
      ring
  have hright : ∀ k : ℕ, u (y + 1 + k) = u (y + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := hstep (y + 1 + k) (by omega)
      rw [this]
      congr 1
      push_cast
      ring
  have hl : u y = 0 := by
    rw [← hleft (y - lo + 1).toNat]
    apply hu0
    left
    have := Int.self_le_toNat (y - lo + 1)
    omega
  have hr : u (y + 1) = 0 := by
    rw [← hright (hi - y).toNat]
    apply hu0
    right
    have := Int.self_le_toNat (hi - y)
    omega
  rw [hsu, hl, hr] at hy
  exact absurd hy (by decide)

/-- after time `q (W + 4) + 1`, every defect with another defect to its left sees a message on
its left, hence moves -/
lemma claim (q : ℕ) (hq : 2 ≤ q) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)
    (W : ℕ) (hW : hi - lo ≤ W) (t : ℕ) (ht : q * (W + 4) + 1 ≤ t)
    (p' p : ℤ) (hp' : (repRun q (finIndicator E) t).s p' = 1)
    (hp : (repRun q (finIndicator E) t).s p = 1) (hlt : p' < p) :
    (repRun q (finIndicator E) t).m (p - 1) = true := by
  have ht1 : 1 ≤ t := by omega
  obtain ⟨hX, hXt⟩ := wl_is q (finIndicator E) t p' hp'
  set X := wl q (finIndicator E) t p' with hXdef
  have hX0 : lo - 1 ≤ X 0 := ((inv q E lo hi hE 0).2.1 (X 0) (by rw [hX.1]; decide)).1
  have hX1 : X 1 = X 0 ∨ X 1 = X 0 - 1 := wl_next q _ X t hX 0 (by omega)
  have hX1lo : lo - 2 ≤ X 1 := by rcases hX1 with h | h <;> omega
  have hphi : p ≤ hi := ((inv q E lo hi hE t).2.1 p (by rw [hp]; decide)).2
  have hpersist : ∀ τ, 1 ≤ τ → τ ≤ t → (repRunFrom q (RepState.init (finIndicator E)) 0 τ).m (X 1)
      = true := fun τ h1 h2 => persist q _ X t hX 1 τ le_rfl h1 h2
  by_cases hc : X 1 ≤ p - 1
  · have hN := (lemma_4_5 q hq).1 1 t ht1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have htr : (q : ℝ) * (W + 4) + 1 ≤ t := by exact_mod_cast ht
    have hdiv : (W : ℝ) + 4 ≤ ((t : ℝ) - 1) / q := by
      rw [le_div_iff₀ hqpos]
      linarith
    have hNW : W + 3 ≤ repGrowthOpp q 1 t := by
      have : (W : ℝ) + 3 ≤ (repGrowthOpp q 1 t : ℝ) := by
        push_cast at hN
        linarith
      exact_mod_cast this
    have hi_le : (p - 1 - X 1).toNat ≤ repGrowthOpp q 1 t := by
      have : (p - 1 - X 1).toNat ≤ W + 1 := by
        have h0 : 0 ≤ p - 1 - X 1 := by omega
        have := Int.toNat_of_nonneg h0
        omega
      omega
    have hm := (lemma_4_5 q hq).2 (RepState.init (finIndicator E)) 0 (X 1) 1 t (by omega) ht1
      hpersist t ht1 le_rfl _ hi_le
    have heq : X 1 + (((p - 1 - X 1).toNat : ℕ) : ℤ) = p - 1 := by
      have h0 : 0 ≤ p - 1 - X 1 := by omega
      rw [Int.toNat_of_nonneg h0]
      ring
    rw [heq] at hm
    exact hm
  · push Not at hc
    have h := interval q _ X t hX 1 le_rfl (t - 1) (by omega) (p - 1)
      (by rw [show 1 + (t - 1) = t by omega, hXt]; omega) hc.le
    rwa [show 1 + (t - 1) = t by omega] at h

end T46

open T46 in
theorem theorem_4_6_proof (q : ℕ) (hq : 2 ≤ q) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : ℤ) (E : Finset ℤ),
      (∀ y ∈ E, (|y - x| : ℝ) ≤ r) →
      (∃ t : ℕ, (t : ℝ) ≤ a * r ∧ ∀ y, (repRun q (finIndicator E) t).s y = 0) ∧
      ∀ t : ℕ, ∀ y : ℤ,
        ((repRun q (finIndicator E) t).e y ≠ 0 → (|y - x| : ℝ) ≤ a * r) ∧
        ((repRun q (finIndicator E) t).s y ≠ 0 → (|y - x| : ℝ) ≤ a * r) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨6 * q + 5, by linarith, ?_⟩
  intro r hr x E hE
  set R : ℤ := ⌊r⌋ with hR
  have hR1 : 1 ≤ R := Int.le_floor.mpr (by simpa using hr)
  have hRr : (R : ℝ) ≤ r := Int.floor_le r
  have hEb : ∀ y ∈ E, x - R ≤ y ∧ y ≤ x + R := by
    intro y hy
    have h := hE y hy
    rw [abs_le] at h
    constructor
    · have : x - y ≤ R := Int.le_floor.mpr (by push_cast; linarith [h.1])
      omega
    · have : y - x ≤ R := Int.le_floor.mpr (by push_cast; linarith [h.2])
      omega
  set W : ℕ := (2 * R).toNat with hWdef
  have hWR : (W : ℤ) = 2 * R := Int.toNat_of_nonneg (by omega)
  have hW : (x + R) - (x - R) ≤ W := by omega
  have hinv := inv q E (x - R) (x + R) hEb
  refine ⟨⟨q * (W + 4) + 1 + (W + 2), ?_, ?_⟩, ?_⟩
  · -- the time bound
    have hWr : (W : ℝ) = 2 * R := by exact_mod_cast hWR
    push_cast
    rw [hWr]
    nlinarith
  · -- no defects at the final time
    have hdesc : ∀ k : ℕ, ∀ y, (repRun q (finIndicator E) (q * (W + 4) + 1 + k)).s y = 1 →
        y ≤ x + R - k := by
      intro k
      induction k with
      | zero =>
        intro y hy
        have := ((hinv _).2.1 y (by rw [hy]; decide)).2
        simpa using this
      | succ k ih =>
        intro y hy
        rw [show q * (W + 4) + 1 + (k + 1) = (q * (W + 4) + 1 + k) + 1 by ring, run_succ,
          step_s] at hy
        set st := repRun q (finIndicator E) (q * (W + 4) + 1 + k) with hst
        by_cases hm1 : st.moves (y + 1)
        · have := ih (y + 1) hm1.1
          push_cast
          omega
        · rw [if_neg hm1, add_zero] at hy
          have hnm : ¬ st.moves y := by
            intro hm
            rw [if_pos hm, hm.1] at hy
            exact absurd hy (by decide)
          rw [if_neg hnm, add_zero] at hy
          obtain ⟨y', hy'ne, hy'⟩ := parity q E (x - R) (x + R) hEb _ y hy
          rcases lt_or_gt_of_ne hy'ne with hlt | hgt
          · exfalso
            apply hnm
            exact ⟨hy, claim q hq E (x - R) (x + R) hEb W hW _ (by omega) y' y hy' hy hlt⟩
          · have := ih y' hy'
            push_cast
            omega
    intro y
    rcases z2 ((repRun q (finIndicator E) (q * (W + 4) + 1 + (W + 2))).s y) with h | h
    · exact h
    · exfalso
      have h1 := hdesc (W + 2) y h
      have h2 := ((hinv _).2.1 y (by rw [h]; decide)).1
      push_cast at h1
      omega
  · intro t y
    have hr0 : (0 : ℝ) ≤ r := by linarith
    constructor
    · intro hy
      obtain ⟨h1, h2⟩ := (hinv t).1 y hy
      have h1' : ((x - R : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
      have h2' : (y : ℝ) ≤ ((x + R : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h1' h2'
      rw [abs_le]
      constructor <;> nlinarith
    · intro hy
      obtain ⟨h1, h2⟩ := (hinv t).2.1 y hy
      have h1' : ((x - R - 1 : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
      have h2' : (y : ℝ) ≤ ((x + R : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h1' h2'
      rw [abs_le]
      constructor <;> nlinarith

end LocalDecodersFT

open LocalDecodersFT

theorem solution (q : ℕ) (hq : 2 ≤ q) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : ℤ) (E : Finset ℤ),
      (∀ y ∈ E, (|y - x| : ℝ) ≤ r) →
      (∃ t : ℕ, (t : ℝ) ≤ a * r ∧ ∀ y, (repRun q (finIndicator E) t).s y = 0) ∧
      ∀ t : ℕ, ∀ y : ℤ,
        ((repRun q (finIndicator E) t).e y ≠ 0 → (|y - x| : ℝ) ≤ a * r) ∧
        ((repRun q (finIndicator E) t).s y ≠ 0 → (|y - x| : ℝ) ≤ a * r) :=
  theorem_4_6_proof q hq
