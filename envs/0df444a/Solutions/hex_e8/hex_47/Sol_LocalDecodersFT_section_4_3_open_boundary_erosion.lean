-- Prove2me | solution 1 for LocalDecodersFT.section_4_3_open_boundary_erosion
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:08:51.407483+00:00
-- url     : https://prove2.me/submissions/933e10c3-ce7e-4345-bc13-965864567fc6

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

set_option autoImplicit false

open LocalDecodersFT

namespace S43

open RepState Classical

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- the state after the (optional) splitting step at time `t` -/
noncomputable def mid (L qs t : ℕ) (st : RepState) : RepState :=
  if t % qs = 0 then repSplit L st else st

lemma run_succ (L q qs : ℕ) (st : RepState) (t : ℕ) :
    repOpenRunFrom L q qs st 0 (t + 1) = repOpenStep L q t (mid L qs t (repOpenRunFrom L q qs st 0 t)) := by
  simp [repOpenRunFrom, repOpenFullStep, mid]

lemma step_E (L q t : ℕ) (st : RepState) : (repOpenStep L q t st).E = st.E := rfl

lemma step_e (L q t : ℕ) (st : RepState) (y : ℤ) (hy : IsQubitSite L y) :
    (repOpenStep L q t st).e y = st.e y +
      (if IsCheckSite L y ∧ (st.openS L y = 1 ∧ st.m (y - 1) = true) then 1 else 0) := by
  simp only [repOpenStep, if_pos hy]

lemma step_e_out (L q t : ℕ) (st : RepState) (y : ℤ) (hy : ¬ IsQubitSite L y) :
    (repOpenStep L q t st).e y = 0 := by
  simp only [repOpenStep, if_neg hy]

lemma openS_check (L : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x) :
    st.openS L x = st.s x := by
  simp only [RepState.openS, if_pos hx]

lemma openS_out (L : ℕ) (st : RepState) (x : ℤ) (hx : ¬ IsCheckSite L x) :
    st.openS L x = 0 := by
  simp only [RepState.openS, if_neg hx]

/-- syndrome of the CA update on the open chain -/
lemma step_s (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x) :
    (repOpenStep L q t st).openS L x = st.openS L x +
      (if IsCheckSite L x ∧ (st.openS L x = 1 ∧ st.m (x - 1) = true) then 1 else 0) +
      (if IsCheckSite L (x + 1) ∧ (st.openS L (x + 1) = 1 ∧ st.m (x + 1 - 1) = true)
        then 1 else 0) := by
  have hq1 : IsQubitSite L x := ⟨hx.1, by have := hx.2; omega⟩
  have hq2 : IsQubitSite L (x + 1) := ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  rw [openS_check _ _ _ hx]
  simp only [RepState.s, step_E, step_e _ _ _ _ _ hq1, step_e _ _ _ _ _ hq2]
  generalize (if IsCheckSite L x ∧ (st.openS L x = 1 ∧ st.m (x - 1) = true) then (1 : ZMod 2)
    else 0) = A
  generalize (if IsCheckSite L (x + 1) ∧ (st.openS L (x + 1) = 1 ∧ st.m (x + 1 - 1) = true)
    then (1 : ZMod 2) else 0) = B
  rw [openS_check _ _ _ hx, RepState.s]
  ring

lemma split_e (L : ℕ) (st : RepState) (y : ℤ) :
    (repSplit L st).e y = st.e y +
      (if 1 ≤ y ∧ y ≤ (L : ℤ) / 2 ∧ st.openS L y = 1 then 1 else 0) +
      (if (L : ℤ) / 2 + 2 ≤ y ∧ y ≤ (L : ℤ) ∧ st.openS L (y - 1) = 1 then 1 else 0) := rfl

lemma split_E (L : ℕ) (st : RepState) : (repSplit L st).E = st.E := rfl

lemma ind_eq (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by
  rcases z2 a with h | h <;> simp [h]

lemma ite3 (P Q : Prop) (a : ZMod 2) [Decidable (P ∧ Q ∧ a = 1)] (hP : P) (hQ : Q) :
    (if P ∧ Q ∧ a = 1 then (1 : ZMod 2) else 0) = a := by
  rcases z2 a with h | h
  · rw [if_neg (by rw [h]; simp)]; exact h.symm
  · rw [if_pos ⟨hP, hQ, h⟩]; exact h.symm

lemma two_zero (a : ZMod 2) : a * 2 = 0 := by
  rcases z2 a with h | h <;> rw [h] <;> decide

/-- the splitting step translates the syndrome outward -/
lemma split_s (L : ℕ) (st : RepState) (z : ℤ) (hz : IsCheckSite L z) :
    (repSplit L st).openS L z =
      if z ≤ (L : ℤ) / 2 - 1 then st.openS L (z + 1)
      else if z ≤ (L : ℤ) / 2 + 1 then 0 else st.openS L (z - 1) := by
  have hz1 := hz.1
  have hz2 := hz.2
  have h2z : (2 : ZMod 2) = 0 := rfl
  rw [openS_check _ _ _ hz]
  simp only [RepState.s, split_E, split_e]
  have hs : st.E z + st.e z + (st.E (z + 1) + st.e (z + 1)) = st.openS L z := by
    rw [openS_check _ _ _ hz]; rfl
  by_cases h1 : z ≤ (L : ℤ) / 2 - 1
  · rw [if_pos h1]
    have hc1 : IsCheckSite L (z + 1) := ⟨by omega, by omega⟩
    rw [if_neg (show ¬ ((L : ℤ) / 2 + 2 ≤ z ∧ z ≤ (L : ℤ) ∧ st.openS L (z - 1) = 1) by omega),
      if_neg (show ¬ ((L : ℤ) / 2 + 2 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ) ∧
        st.openS L (z + 1 - 1) = 1) by omega)]
    rw [ite3 _ _ _ hz1 (by omega), ite3 _ _ _ (by omega) (by omega)]
    linear_combination hs + st.openS L z * h2z
  · rw [if_neg h1]
    by_cases h2 : z ≤ (L : ℤ) / 2 + 1
    · rw [if_pos h2]
      by_cases h3 : z ≤ (L : ℤ) / 2
      · rw [ite3 _ _ _ hz1 h3,
          if_neg (show ¬ ((L : ℤ) / 2 + 2 ≤ z ∧ z ≤ (L : ℤ) ∧ st.openS L (z - 1) = 1) by omega),
          if_neg (show ¬ (1 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ) / 2 ∧ st.openS L (z + 1) = 1) by omega),
          if_neg (show ¬ ((L : ℤ) / 2 + 2 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ) ∧
            st.openS L (z + 1 - 1) = 1) by omega)]
        linear_combination hs + st.openS L z * h2z
      · rw [if_neg (show ¬ (1 ≤ z ∧ z ≤ (L : ℤ) / 2 ∧ st.openS L z = 1) by omega),
          if_neg (show ¬ ((L : ℤ) / 2 + 2 ≤ z ∧ z ≤ (L : ℤ) ∧ st.openS L (z - 1) = 1) by omega),
          if_neg (show ¬ (1 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ) / 2 ∧ st.openS L (z + 1) = 1) by omega),
          ite3 _ _ _ (by omega) (by omega), add_sub_cancel_right]
        linear_combination hs + st.openS L z * h2z
    · rw [if_neg h2]
      rw [if_neg (show ¬ (1 ≤ z ∧ z ≤ (L : ℤ) / 2 ∧ st.openS L z = 1) by omega),
        ite3 _ _ _ (by omega) (by omega),
        if_neg (show ¬ (1 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ) / 2 ∧ st.openS L (z + 1) = 1) by omega),
        ite3 _ _ _ (by omega) (by omega), add_sub_cancel_right]
      linear_combination hs + st.openS L z * h2z

/-! ### Message rules -/

lemma step_m_out (L q t : ℕ) (st : RepState) (x : ℤ) (hx : ¬ IsCheckSite L x) :
    (repOpenStep L q t st).m x = false := by
  simp only [repOpenStep, if_neg hx]

lemma step_m_iff (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x) :
    (repOpenStep L q t st).m x = true ↔
      (st.openS L x = 1 ∨ (IsCheckSite L (x + 1) ∧ (st.openS L (x + 1) = 1 ∧
        st.m (x + 1 - 1) = true)) ∨
        (st.openS L x = 0 ∧ st.m x = false ∧ t % q = 0 ∧ st.m (x - 1) = true) ∨
        (st.openS L x = 0 ∧ st.m x = true ∧ st.m (x - 1) = true)) := by
  simp only [repOpenStep, if_pos hx, decide_eq_true_eq]

lemma step_m_defect (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x)
    (h : st.openS L x = 1) : (repOpenStep L q t st).m x = true :=
  (step_m_iff L q t st x hx).2 (Or.inl h)

lemma step_m_arrival (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x)
    (hx1 : IsCheckSite L (x + 1)) (h1 : st.openS L (x + 1) = 1) (h2 : st.m x = true) :
    (repOpenStep L q t st).m x = true :=
  (step_m_iff L q t st x hx).2 (Or.inr (Or.inl ⟨hx1, h1, by rwa [add_sub_cancel_right]⟩))

lemma step_m_persist (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x)
    (h1 : st.m x = true) (h2 : st.m (x - 1) = true) : (repOpenStep L q t st).m x = true := by
  rcases z2 (st.openS L x) with h | h
  · exact (step_m_iff L q t st x hx).2 (Or.inr (Or.inr (Or.inr ⟨h, h1, h2⟩)))
  · exact step_m_defect L q t st x hx h

lemma step_m_grow (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x)
    (ht : t % q = 0) (h2 : st.m (x - 1) = true) : (repOpenStep L q t st).m x = true := by
  by_cases h1 : st.m x = true
  · exact step_m_persist L q t st x hx h1 h2
  · simp only [Bool.not_eq_true] at h1
    rcases z2 (st.openS L x) with h | h
    · exact (step_m_iff L q t st x hx).2 (Or.inr (Or.inr (Or.inl ⟨h, h1, ht, h2⟩)))
    · exact step_m_defect L q t st x hx h

lemma step_m_cases (L q t : ℕ) (st : RepState) (x : ℤ)
    (h : (repOpenStep L q t st).m x = true) :
    IsCheckSite L x ∧ (st.openS L x = 1 ∨ (IsCheckSite L (x + 1) ∧ st.openS L (x + 1) = 1 ∧
      st.m x = true) ∨ st.m (x - 1) = true) := by
  by_cases hx : IsCheckSite L x
  · refine ⟨hx, ?_⟩
    rcases (step_m_iff L q t st x hx).1 h with h1 | ⟨h1, h2, h3⟩ | h1 | h1
    · exact Or.inl h1
    · rw [add_sub_cancel_right] at h3; exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr h1.2.2.2)
    · exact Or.inr (Or.inr h1.2.2)
  · rw [step_m_out L q t st x hx] at h; exact absurd h (by decide)

lemma split_m (L : ℕ) (st : RepState) (y : ℤ) :
    (repSplit L st).m y = if IsCheckSite L y then
        (if y ≤ (L : ℤ) / 2 - 1 then st.m (y + 1)
         else if y = (L : ℤ) / 2 then st.m ((L : ℤ) / 2)
         else if y = (L : ℤ) / 2 + 1 then st.m ((L : ℤ) / 2 + 1)
         else st.m (y - 1))
      else false := rfl

/-! ### Where defects come from -/

/-- the defect at `x` moves left in the CA update -/
def Mv (L : ℕ) (st : RepState) (x : ℤ) : Prop :=
  IsCheckSite L x ∧ (st.openS L x = 1 ∧ st.m (x - 1) = true)

lemma ca_origin (L q t : ℕ) (st : RepState) (x : ℤ) (hx : IsCheckSite L x)
    (h : (repOpenStep L q t st).openS L x ≠ 0) :
    (st.openS L x = 1 ∧ ¬ Mv L st x) ∨ Mv L st (x + 1) := by
  rw [step_s L q t st x hx] at h
  by_cases h2 : Mv L st (x + 1)
  · exact Or.inr h2
  · left
    have h2' : ¬ (IsCheckSite L (x + 1) ∧ (st.openS L (x + 1) = 1 ∧ st.m (x + 1 - 1) = true)) :=
      h2
    rw [if_neg h2', add_zero] at h
    rcases z2 (st.openS L x) with h0 | h0
    · exfalso
      have : ¬ (IsCheckSite L x ∧ (st.openS L x = 1 ∧ st.m (x - 1) = true)) := by
        rintro ⟨_, h3, _⟩; rw [h0] at h3; exact absurd h3 (by decide)
      rw [if_neg this, h0] at h
      exact h rfl
    · refine ⟨h0, fun hm => ?_⟩
      have hm' : IsCheckSite L x ∧ (st.openS L x = 1 ∧ st.m (x - 1) = true) := hm
      rw [if_pos hm', h0] at h
      exact h rfl

lemma split_origin (L : ℕ) (st : RepState) (z : ℤ) (hz : IsCheckSite L z)
    (h : (repSplit L st).openS L z ≠ 0) :
    (z ≤ (L : ℤ) / 2 - 1 ∧ st.openS L (z + 1) = (repSplit L st).openS L z) ∨
      ((L : ℤ) / 2 + 2 ≤ z ∧ st.openS L (z - 1) = (repSplit L st).openS L z) := by
  rw [split_s L st z hz] at h ⊢
  by_cases h1 : z ≤ (L : ℤ) / 2 - 1
  · left; rw [if_pos h1]; exact ⟨h1, rfl⟩
  · rw [if_neg h1] at h ⊢
    by_cases h2 : z ≤ (L : ℤ) / 2 + 1
    · rw [if_pos h2] at h; exact absurd rfl h
    · rw [if_neg h2]; right; exact ⟨by omega, rfl⟩

/-- the split image of a position -/
def sp (L : ℕ) (y : ℤ) : ℤ := if y ≤ (L : ℤ) / 2 then y - 1 else y + 1

/-- the split image of the right end of a covered interval (the centre copies) -/
def sp' (L : ℕ) (y : ℤ) : ℤ :=
  if y ≤ (L : ℤ) / 2 - 1 then y - 1 else if y = (L : ℤ) / 2 then y else y + 1

/-- the image of a position under the optional split at time `t` -/
def fl (L qs t : ℕ) (y : ℤ) : ℤ := if t % qs = 0 then sp L y else y

def fl' (L qs t : ℕ) (y : ℤ) : ℤ := if t % qs = 0 then sp' L y else y

/-! ### The run, the defect-message invariant and backward traces -/

section run

variable (L q qs : ℕ) (E : Finset ℤ)

/-- the run from the default configuration -/
noncomputable def R (t : ℕ) : RepState :=
  repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t

/-- the state after the optional split at time `t` -/
noncomputable def Mst (t : ℕ) : RepState := mid L qs t (R L q qs E t)

lemma R_succ (t : ℕ) : R L q qs E (t + 1) = repOpenStep L q t (Mst L q qs E t) :=
  run_succ L q qs _ t

lemma check_of_openS {st : RepState} {x : ℤ} (h : st.openS L x ≠ 0) : IsCheckSite L x := by
  by_contra hx
  exact h (openS_out L st x hx)

/-- defects carry messages after the first step -/
lemma J1_R (t : ℕ) (x : ℤ) (h : (R L q qs E (t + 1)).openS L x ≠ 0) :
    (R L q qs E (t + 1)).m x = true := by
  have hx := check_of_openS L h
  rw [R_succ] at h ⊢
  rcases ca_origin L q t _ x hx h with ⟨h1, _⟩ | ⟨hx1, h1, h2⟩
  · exact step_m_defect L q t _ x hx h1
  · rw [add_sub_cancel_right] at h2
    exact step_m_arrival L q t _ x hx hx1 h1 h2

lemma J1_M (t : ℕ) (ht : 1 ≤ t) (x : ℤ) (h : (Mst L q qs E t).openS L x ≠ 0) :
    (Mst L q qs E t).m x = true := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hx := check_of_openS L h
  unfold Mst mid at h ⊢
  by_cases hs : (t + 1) % qs = 0
  · rw [if_pos hs] at h ⊢
    rw [split_m, if_pos hx]
    rcases split_origin L _ x hx h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1]
      exact J1_R L q qs E t _ (by rw [h2]; exact h)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact J1_R L q qs E t _ (by rw [h2]; exact h)
  · rw [if_neg hs] at h ⊢
    exact J1_R L q qs E t x h

/-- predecessor through the CA update -/
noncomputable def predCA (st : RepState) (p : ℤ) : ℤ := by
  classical exact if Mv L st (p + 1) then p + 1 else p

/-- predecessor through the optional split -/
def predSp (t : ℕ) (z : ℤ) : ℤ :=
  if t % qs = 0 then (if z ≤ (L : ℤ) / 2 - 1 then z + 1 else z - 1) else z

/-- `back T p k`: the position at time `T - k` of the trace ending at `(p, T)` -/
noncomputable def back (T : ℕ) (p : ℤ) : ℕ → ℤ
  | 0 => p
  | k + 1 => predSp L qs (T - (k + 1))
      (predCA L (Mst L q qs E (T - (k + 1))) (back T p k))

/-- the trace: position at time `s` of the defect that is at `p` at time `T` -/
noncomputable def X (T : ℕ) (p : ℤ) (s : ℕ) : ℤ := back L q qs E T p (T - s)

lemma X_T (T : ℕ) (p : ℤ) : X L q qs E T p T = p := by simp [X, back]

lemma X_pred (T : ℕ) (p : ℤ) (s : ℕ) (hs : s < T) :
    X L q qs E T p s = predSp L qs s (predCA L (Mst L q qs E s) (X L q qs E T p (s + 1))) := by
  simp only [X]
  rw [show T - s = (T - (s + 1)) + 1 by omega, back, show T - (T - (s + 1) + 1) = s by omega]

lemma trace_step (T : ℕ) (p : ℤ) (s : ℕ) (hs : s < T)
    (hdef : (R L q qs E (s + 1)).openS L (X L q qs E T p (s + 1)) ≠ 0) :
    (R L q qs E s).openS L (X L q qs E T p s) ≠ 0 ∧
      (Mst L q qs E s).openS L (fl L qs s (X L q qs E T p s)) ≠ 0 ∧
      (X L q qs E T p (s + 1) = fl L qs s (X L q qs E T p s) ∨
        (X L q qs E T p (s + 1) = fl L qs s (X L q qs E T p s) - 1 ∧
          Mv L (Mst L q qs E s) (fl L qs s (X L q qs E T p s)))) := by
  classical
  set P := X L q qs E T p (s + 1) with hP
  set M := Mst L q qs E s with hM
  have hx := check_of_openS L hdef
  rw [R_succ] at hdef
  -- the mid-state position
  obtain ⟨A, hA, hAdef, hPA⟩ : ∃ A, predCA L M P = A ∧ M.openS L A ≠ 0 ∧
      (P = A ∨ (P = A - 1 ∧ Mv L M A)) := by
    by_cases hm : Mv L M (P + 1)
    · refine ⟨P + 1, by simp [predCA, hm], by rw [hm.2.1]; decide, Or.inr ⟨by ring, hm⟩⟩
    · rcases ca_origin L q s M P hx hdef with ⟨h1, _⟩ | h1
      · exact ⟨P, by simp [predCA, hm], by rw [h1]; decide, Or.inl rfl⟩
      · exact absurd h1 hm
  have hXs := X_pred L q qs E T p s hs
  rw [← hP, hA] at hXs
  have hAx := check_of_openS L hAdef
  by_cases hsp : s % qs = 0
  · have hMs : M = repSplit L (R L q qs E s) := by
      rw [hM]; unfold Mst mid; rw [if_pos hsp]
    rw [hMs] at hAdef
    rcases split_origin L _ A hAx hAdef with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : X L q qs E T p s = A + 1 := by rw [hXs]; simp [predSp, hsp, h1]
      have e2 : fl L qs s (X L q qs E T p s) = A := by
        rw [e1]; simp only [fl, sp, if_pos hsp]; rw [if_pos (by omega)]; ring
      refine ⟨by rw [e1, h2]; exact hAdef, by rw [e2, hMs]; exact hAdef, ?_⟩
      rw [e2]; exact hPA
    · have e1 : X L q qs E T p s = A - 1 := by
        rw [hXs]; simp only [predSp, if_pos hsp]; rw [if_neg (by omega)]
      have e2 : fl L qs s (X L q qs E T p s) = A := by
        rw [e1]; simp only [fl, sp, if_pos hsp]; rw [if_neg (by omega)]; ring
      refine ⟨by rw [e1, h2]; exact hAdef, by rw [e2, hMs]; exact hAdef, ?_⟩
      rw [e2]; exact hPA
  · have hMs : M = R L q qs E s := by
      rw [hM]; unfold Mst mid; rw [if_neg hsp]
    have e1 : X L q qs E T p s = A := by rw [hXs]; simp [predSp, hsp]
    have e2 : fl L qs s (X L q qs E T p s) = A := by rw [e1]; simp [fl, hsp]
    refine ⟨by rw [e1, ← hMs]; exact hAdef, by rw [e2]; exact hAdef, ?_⟩
    rw [e2]; exact hPA

lemma trace_def (T : ℕ) (p : ℤ) (hp : (R L q qs E T).openS L p ≠ 0) :
    ∀ s, s ≤ T → (R L q qs E s).openS L (X L q qs E T p s) ≠ 0 := by
  intro s hs
  induction h : T - s generalizing s with
  | zero =>
    have : s = T := by omega
    subst this; rw [X_T]; exact hp
  | succ k ih =>
    have h1 := ih (s + 1) (by omega) (by omega)
    exact (trace_step L q qs E T p s (by omega) h1).1

end run

lemma split_cover (L : ℕ) (st : RepState) (A F : ℤ)
    (hcov : ∀ y, A ≤ y → y ≤ F → IsCheckSite L y → st.m y = true) :
    ∀ y, sp L A ≤ y → y ≤ sp' L F → IsCheckSite L y → (repSplit L st).m y = true := by
  intro y h1 h2 hy
  have hy1 := hy.1
  have hy2 := hy.2
  rw [split_m, if_pos hy]
  unfold sp at h1
  unfold sp' at h2
  split_ifs at h1 h2 ⊢ <;> first
    | (apply hcov <;> first | omega | exact ⟨by omega, by omega⟩)
    | omega

lemma sp_le_sp' (L : ℕ) (a b : ℤ) (h : a ≤ b) : sp L a ≤ sp' L b := by
  unfold sp sp'; split_ifs <;> omega

lemma fl_le_fl' (L qs t : ℕ) (a b : ℤ) (h : a ≤ b) : fl L qs t a ≤ fl' L qs t b := by
  unfold fl fl'; split_ifs
  · exact sp_le_sp' L a b h
  · exact h

/-- the right end of the covered interval: `G x1 (s - 1)` at time `s` -/
def G (L q qs : ℕ) (x1 : ℤ) : ℕ → ℤ
  | 0 => x1
  | k + 1 => min ((L : ℤ) - 1) (fl' L qs (k + 1) (G L q qs x1 k) + if (k + 1) % q = 0 then 1 else 0)

section cover

variable (L q qs : ℕ) (E : Finset ℤ)

lemma mid_cover (s : ℕ) (A F : ℤ)
    (hcov : ∀ y, A ≤ y → y ≤ F → IsCheckSite L y → (R L q qs E s).m y = true) :
    ∀ y, fl L qs s A ≤ y → y ≤ fl' L qs s F → IsCheckSite L y → (Mst L q qs E s).m y = true := by
  unfold Mst mid fl fl'
  split_ifs
  · exact split_cover L _ A F hcov
  · exact hcov

/-- the trace's swept interval and the message cone ahead of it are covered -/
lemma cover (T : ℕ) (p : ℤ) (hp : (R L q qs E T).openS L p ≠ 0) :
    ∀ s, 1 ≤ s → s ≤ T →
      (∀ y, X L q qs E T p s ≤ y → y ≤ G L q qs (X L q qs E T p 1) (s - 1) →
        IsCheckSite L y → (R L q qs E s).m y = true) ∧
      X L q qs E T p s ≤ G L q qs (X L q qs E T p 1) (s - 1) := by
  intro s hs1 hsT
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [zero_add] at *
      refine ⟨?_, by simp [G]⟩
      intro y h1 h2 _
      have hy : y = X L q qs E T p 1 := by simp [G] at h2; omega
      rw [hy]
      exact J1_R L q qs E 0 _ (trace_def L q qs E T p hp 1 hsT)
    · obtain ⟨hcov, hle⟩ := ih hs (by omega)
      have hdef := trace_def L q qs E T p hp (s + 1) hsT
      obtain ⟨_, hA, hPA⟩ := trace_step L q qs E T p s (by omega) hdef
      set A' := fl L qs s (X L q qs E T p s) with hA'
      set F' := fl' L qs s (G L q qs (X L q qs E T p 1) (s - 1)) with hF'
      have hmid := mid_cover L q qs E s _ _ hcov
      have hAF : A' ≤ F' := fl_le_fl' L qs s _ _ hle
      have hAx := check_of_openS L hA
      have hG : G L q qs (X L q qs E T p 1) (s + 1 - 1) =
          min ((L : ℤ) - 1) (F' + if s % q = 0 then 1 else 0) := by
        rw [show s + 1 - 1 = (s - 1) + 1 by omega, G, show s - 1 + 1 = s by omega]
      rw [hG]
      constructor
      · intro y h1 h2 hy
        rw [R_succ]
        by_cases hyA : y < A'
        · rcases hPA with h | ⟨h, hmv⟩
          · omega
          · have hyeq : y = A' - 1 := by omega
            rw [hyeq]
            exact step_m_arrival L q s _ _ (by rw [← hyeq]; exact hy)
              (by rw [sub_add_cancel]; exact hAx) (by rw [sub_add_cancel]; exact hmv.2.1)
              hmv.2.2
        · by_cases hyA' : y = A'
          · rw [hyA']
            rcases z2 ((Mst L q qs E s).openS L A') with h | h
            · exact absurd h hA
            · exact step_m_defect L q s _ _ hAx h
          · by_cases hyF : y ≤ F'
            · exact step_m_persist L q s _ _ hy (hmid y (by omega) hyF hy)
                (hmid (y - 1) (by omega) (by omega) ⟨by have := hAx.1; omega, by
                  have := hy.2; omega⟩)
            · have hsq : s % q = 0 := by
                by_contra hc
                simp only [if_neg hc, add_zero] at h2
                omega
              simp only [if_pos hsq] at h2
              have hyF1 : y = F' + 1 := by omega
              have hFc : IsCheckSite L F' := ⟨by have := hAx.1; omega, by have := hy.2; omega⟩
              have hmF : (Mst L q qs E s).m (y - 1) = true := by
                rw [hyF1, add_sub_cancel_right]
                exact hmid F' hAF le_rfl hFc
              exact step_m_grow L q s _ _ hy hsq hmF
      · have hAL : A' ≤ (L : ℤ) - 1 := hAx.2
        rcases hPA with h | ⟨h, _⟩
        · rw [h]; apply le_min hAL; split_ifs <;> omega
        · rw [h]; apply le_min (by omega); split_ifs <;> omega

end cover

/-! ### Counting -/

/-- `#{j < k : m ∣ j}` -/
def cnt (m k : ℕ) : ℕ := ((Finset.range k).filter (fun j => j % m = 0)).card

lemma cnt_succ (m k : ℕ) : cnt m (k + 1) = cnt m k + if k % m = 0 then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma cnt_eq (m k : ℕ) (hm : 0 < m) : cnt m k = (k + m - 1) / m := by
  induction k with
  | zero =>
    simp only [cnt, Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | succ k ih =>
    rw [cnt_succ, ih, show k + 1 + m - 1 = (k + m - 1) + 1 by omega, Nat.succ_div]
    congr 1
    have : (m ∣ k + m - 1 + 1) ↔ k % m = 0 := by
      rw [show k + m - 1 + 1 = k + m by omega, Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
    by_cases h : k % m = 0
    · rw [if_pos h, if_pos (this.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]

lemma div_succ_eq (m k : ℕ) (hm : 0 < m) :
    (k + 1) / m = k / m + if (k + 1) % m = 0 then 1 else 0 := by
  rw [Nat.succ_div]
  congr 1
  by_cases h : (k + 1) % m = 0
  · rw [if_pos h, if_pos (Nat.dvd_of_mod_eq_zero h)]
  · rw [if_neg h, if_neg (fun h' => h (Nat.mod_eq_zero_of_dvd h'))]

/-- the number of splits before time `t` -/
def nsp (qs t : ℕ) : ℕ := cnt qs t

lemma fl'_ge (L qs t : ℕ) (y : ℤ) : y - (if t % qs = 0 then 1 else 0) ≤ fl' L qs t y := by
  unfold fl' sp'; split_ifs <;> omega

lemma fl'_top (L qs t : ℕ) (hL : 1 ≤ L) : (L : ℤ) - 1 ≤ fl' L qs t ((L : ℤ) - 1) := by
  unfold fl' sp'; split_ifs <;> omega

lemma G_le (L q qs : ℕ) (x1 : ℤ) (hx1 : x1 ≤ (L : ℤ) - 1) : ∀ k, G L q qs x1 k ≤ (L : ℤ) - 1 := by
  intro k
  cases k with
  | zero => exact hx1
  | succ k => exact min_le_left _ _

lemma G_lb (L q qs : ℕ) (hq : 0 < q) (hqs : 0 < qs) (hL : 1 ≤ L) (x1 : ℤ)
    (hx1 : x1 ≤ (L : ℤ) - 1) :
    ∀ k, G L q qs x1 k = (L : ℤ) - 1 ∨ x1 + ((k / q : ℕ) : ℤ) - ((k / qs : ℕ) : ℤ) ≤ G L q qs x1 k := by
  intro k
  induction k with
  | zero => right; simp [G]
  | succ k ih =>
    have e1 := div_succ_eq q k hq
    have e2 := div_succ_eq qs k hqs
    have hGk := G_le L q qs x1 hx1 k
    rcases ih with h | h
    · left
      simp only [G]
      apply le_antisymm (min_le_left _ _)
      apply le_min le_rfl
      have := fl'_top L qs (k + 1) hL
      rw [h]
      split_ifs <;> omega
    · simp only [G]
      have h3 := fl'_ge L qs (k + 1) (G L q qs x1 k)
      by_cases hm : (L : ℤ) - 1 ≤ fl' L qs (k + 1) (G L q qs x1 k) +
          if (k + 1) % q = 0 then 1 else 0
      · left; exact min_eq_left hm
      · right
        rw [min_eq_right (by omega)]
        rw [e1, e2]
        push_cast
        split_ifs at h3 ⊢ <;> omega

/-! ### Lower and upper bounds -/

section bounds

variable (L q qs : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)

lemma nsp_succ (t : ℕ) : nsp qs (t + 1) = nsp qs t + if t % qs = 0 then 1 else 0 := cnt_succ qs t

lemma mid_defect (t : ℕ) (z : ℤ) (h : (Mst L q qs E t).openS L z ≠ 0) :
    ∃ y, (R L q qs E t).openS L y ≠ 0 ∧ (y = z ∨ (t % qs = 0 ∧ (y = z + 1 ∨ y = z - 1))) := by
  have hz := check_of_openS L h
  unfold Mst mid at h
  by_cases hs : t % qs = 0
  · rw [if_pos hs] at h
    rcases split_origin L _ z hz h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact ⟨z + 1, by rw [h2]; exact h, Or.inr ⟨hs, Or.inl rfl⟩⟩
    · exact ⟨z - 1, by rw [h2]; exact h, Or.inr ⟨hs, Or.inr rfl⟩⟩
  · rw [if_neg hs] at h
    exact ⟨z, h, Or.inl rfl⟩

lemma mid_msg (t : ℕ) (z : ℤ) (h : (Mst L q qs E t).m z = true) :
    ∃ y, (R L q qs E t).m y = true ∧ (y = z ∨ (t % qs = 0 ∧ (y = z + 1 ∨ y = z - 1))) := by
  unfold Mst mid at h
  by_cases hs : t % qs = 0
  · rw [if_pos hs, split_m] at h
    split_ifs at h with h1 h2 h3 h4
    · exact ⟨z + 1, h, Or.inr ⟨hs, Or.inl rfl⟩⟩
    · exact ⟨_, h, Or.inl h3.symm⟩
    · exact ⟨_, h, Or.inl h4.symm⟩
    · exact ⟨z - 1, h, Or.inr ⟨hs, Or.inr rfl⟩⟩
  · rw [if_neg hs] at h
    exact ⟨z, h, Or.inl rfl⟩

lemma init_defect (y : ℤ) (h : (R L q qs E 0).openS L y ≠ 0) : y ∈ E ∨ y + 1 ∈ E := by
  by_contra hc
  push Not at hc
  apply h
  have hx := check_of_openS L h
  rw [openS_check _ _ _ hx]
  simp [R, repOpenRunFrom, RepState.init, RepState.s, finIndicator, hc.1, hc.2]

include hE in
lemma lb_inv : ∀ t, (∀ y, (R L q qs E t).openS L y ≠ 0 → lo - 1 - nsp qs t ≤ y) ∧
    (∀ y, (R L q qs E t).m y = true → lo - 1 - nsp qs t ≤ y) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases init_defect L q qs E y hy with h | h
      · have := hE y h; simp [nsp, cnt]; omega
      · have := hE _ h; simp [nsp, cnt]; omega
    · simp [R, repOpenRunFrom, RepState.init] at hy
  | succ t ih =>
    obtain ⟨ihd, ihm⟩ := ih
    have hn := nsp_succ qs t
    have hMd : ∀ z, (Mst L q qs E t).openS L z ≠ 0 → lo - 1 - nsp qs (t + 1) ≤ z := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := mid_defect L q qs E t z hz
      have := ihd y hy
      rcases hyz with h | ⟨hs, h | h⟩ <;> simp only [hn] at * <;> split_ifs at * <;> omega
    have hMm : ∀ z, (Mst L q qs E t).m z = true → lo - 1 - nsp qs (t + 1) ≤ z := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := mid_msg L q qs E t z hz
      have := ihm y hy
      rcases hyz with h | ⟨hs, h | h⟩ <;> simp only [hn] at * <;> split_ifs at * <;> omega
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hxc := check_of_openS L hx
      rw [R_succ] at hx
      rcases ca_origin L q t _ x hxc hx with ⟨h1, _⟩ | ⟨_, _, h2⟩
      · exact hMd x (by rw [h1]; decide)
      · rw [add_sub_cancel_right] at h2; exact hMm x h2
    · rw [R_succ] at hx
      obtain ⟨_, h | ⟨_, _, h⟩ | h⟩ := step_m_cases L q t _ x hx
      · exact hMd x (by rw [h]; decide)
      · exact hMm x h
      · have := hMm _ h; omega

include hE in
lemma ub_inv : ∀ t, ∀ y, (R L q qs E t).openS L y ≠ 0 → y ≤ hi + nsp qs t := by
  intro t
  induction t with
  | zero =>
    intro y hy
    rcases init_defect L q qs E y hy with h | h
    · have := hE y h; simp [nsp, cnt]; omega
    · have := hE _ h; simp [nsp, cnt]; omega
  | succ t ih =>
    have hn := nsp_succ qs t
    have hMd : ∀ z, (Mst L q qs E t).openS L z ≠ 0 → z ≤ hi + nsp qs (t + 1) := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := mid_defect L q qs E t z hz
      have := ih y hy
      rcases hyz with h | ⟨hs, h | h⟩ <;> simp only [hn] at * <;> split_ifs at * <;> omega
    intro x hx
    have hxc := check_of_openS L hx
    rw [R_succ] at hx
    rcases ca_origin L q t _ x hxc hx with ⟨h1, _⟩ | ⟨_, h1, _⟩
    · exact hMd x (by rw [h1]; decide)
    · have := hMd (x + 1) (by rw [h1]; decide); omega

end bounds

/-! ### The flooding invariant -/

/-- every check site between two defects carries a message -/
def Flood (L : ℕ) (st : RepState) : Prop :=
  ∀ a b y, st.openS L a ≠ 0 → st.openS L b ≠ 0 → a ≤ y → y ≤ b → IsCheckSite L y → st.m y = true

lemma sp_le_sp'_self (L : ℕ) (b : ℤ) : sp L b ≤ sp' L b := by
  unfold sp sp'; split_ifs <;> omega

lemma flood_split (L : ℕ) (st : RepState) (h : Flood L st) : Flood L (repSplit L st) := by
  intro a b y ha hb hay hyb hy
  have hac := check_of_openS L ha
  have hbc := check_of_openS L hb
  obtain ⟨a0, ha0, hsa⟩ : ∃ a0, st.openS L a0 ≠ 0 ∧ sp L a0 = a := by
    rcases split_origin L st a hac ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a + 1, by rw [h2]; exact ha, by unfold sp; rw [if_pos (by omega)]; ring⟩
    · exact ⟨a - 1, by rw [h2]; exact ha, by unfold sp; rw [if_neg (by omega)]; ring⟩
  obtain ⟨b0, hb0, hsb⟩ : ∃ b0, st.openS L b0 ≠ 0 ∧ sp L b0 = b := by
    rcases split_origin L st b hbc hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨b + 1, by rw [h2]; exact hb, by unfold sp; rw [if_pos (by omega)]; ring⟩
    · exact ⟨b - 1, by rw [h2]; exact hb, by unfold sp; rw [if_neg (by omega)]; ring⟩
  apply split_cover L st a0 b0 (fun z h1 h2 hz => h a0 b0 z ha0 hb0 h1 h2 hz) y
    (by rw [hsa]; exact hay) (le_trans hyb (by rw [← hsb]; exact sp_le_sp'_self L b0)) hy

lemma flood_ca (L q t : ℕ) (st : RepState) (h : Flood L st) : Flood L (repOpenStep L q t st) := by
  intro a b y ha hb hay hyb hy
  have hac := check_of_openS L ha
  have hbc := check_of_openS L hb
  -- the origin of `b`
  obtain ⟨b0, hb0, hbb⟩ : ∃ b0, st.openS L b0 ≠ 0 ∧ b ≤ b0 := by
    rcases ca_origin L q t st b hbc hb with ⟨h1, _⟩ | ⟨_, h1, _⟩
    · exact ⟨b, by rw [h1]; decide, le_rfl⟩
    · exact ⟨b + 1, by rw [h1]; decide, by omega⟩
  rcases ca_origin L q t st a hac ha with ⟨h1, _⟩ | ⟨hc1, h1, h2⟩
  · -- `a` is a stationary defect
    by_cases hya : y = a
    · rw [hya]; exact step_m_defect L q t st a hac h1
    · exact step_m_persist L q t st y hy
        (h a b0 y (by rw [h1]; decide) hb0 hay (by omega) hy)
        (h a b0 (y - 1) (by rw [h1]; decide) hb0 (by omega) (by omega)
          ⟨by have := hac.1; omega, by have := hy.2; omega⟩)
  · -- `a` arrived from `a + 1`
    rw [add_sub_cancel_right] at h2
    by_cases hya : y = a
    · rw [hya]; exact step_m_arrival L q t st a hac hc1 h1 h2
    · by_cases hya1 : y = a + 1
      · rw [hya1]; exact step_m_defect L q t st (a + 1) hc1 h1
      · exact step_m_persist L q t st y hy
          (h (a + 1) b0 y (by rw [h1]; decide) hb0 (by omega) (by omega) hy)
          (h (a + 1) b0 (y - 1) (by rw [h1]; decide) hb0 (by omega) (by omega)
            ⟨by have := hac.1; omega, by have := hy.2; omega⟩)

lemma flood_mid (L q qs : ℕ) (E : Finset ℤ) (t : ℕ) (h : Flood L (R L q qs E t)) :
    Flood L (Mst L q qs E t) := by
  unfold Mst mid
  split_ifs
  · exact flood_split L _ h
  · exact h

section flood

variable (L q qs : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)

include hE in
lemma flood_est (hq : 0 < q) (hqs : 0 < qs) (T : ℕ) (hT1 : 1 ≤ T)
    (hT : hi + (((T + qs - 1) / qs : ℕ) : ℤ) ≤
      lo - 2 + (((T - 1) / q : ℕ) : ℤ) - (((T - 1) / qs : ℕ) : ℤ)) :
    Flood L (R L q qs E T) := by
  intro a b y ha hb hay hyb hy
  have hcov := (cover L q qs E T a ha T hT1 le_rfl).1
  rw [X_T] at hcov
  apply hcov y hay _ hy
  have hx1def := trace_def L q qs E T a ha 1 hT1
  have hx1c := check_of_openS L hx1def
  have hL : 1 ≤ L := by have := hx1c.1; have := hx1c.2; omega
  have hx1lo := (lb_inv L q qs E lo hi hE 1).1 _ hx1def
  have hn1 : nsp qs 1 = 1 := by
    rw [nsp, cnt_eq qs 1 hqs, show 1 + qs - 1 = qs by omega, Nat.div_self hqs]
  rw [hn1] at hx1lo
  have hb1 := ub_inv L q qs E lo hi hE T b hb
  have hnT : nsp qs T = (T + qs - 1) / qs := cnt_eq qs T hqs
  rw [hnT] at hb1
  have hbc := check_of_openS L hb
  rcases G_lb L q qs hq hqs hL _ hx1c.2 (T - 1) with h | h
  · rw [h]; exact le_trans hyb hbc.2
  · push_cast at hx1lo
    omega

include hE in
lemma flood_all (hq : 0 < q) (hqs : 0 < qs) (T : ℕ) (hT1 : 1 ≤ T)
    (hT : hi + (((T + qs - 1) / qs : ℕ) : ℤ) ≤
      lo - 2 + (((T - 1) / q : ℕ) : ℤ) - (((T - 1) / qs : ℕ) : ℤ)) :
    ∀ t, T ≤ t → Flood L (R L q qs E t) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le ht with h | h
    · rw [← h]; exact flood_est L q qs E lo hi hE hq hqs T hT1 hT
    · rw [R_succ]
      exact flood_ca L q t _ (flood_mid L q qs E t (ih (by omega)))

end flood

/-! ### Parity away from the boundaries -/

lemma tele (f : ℕ → ZMod 2) (n : ℕ) : ∑ i ∈ Finset.range n, (f i + f (i + 1)) = f 0 + f n := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; rcases z2 (f 0) with h | h <;> rw [h] <;> decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have : f n + f n = 0 := by rcases z2 (f n) with h | h <;> rw [h] <;> decide
    linear_combination this

lemma parity (L : ℕ) (st : RepState) (h1 : st.E 1 + st.e 1 = 0)
    (hL : st.E (L : ℤ) + st.e (L : ℤ) = 0) (p : ℤ) (hp : st.openS L p ≠ 0) :
    ∃ p', p' ≠ p ∧ st.openS L p' ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hpc := check_of_openS L hp
  set u : ℤ → ZMod 2 := fun z => st.E z + st.e z with hu
  have hsum := tele (fun i : ℕ => u (1 + i)) (L - 1)
  have hpc1 := hpc.1
  have hpc2 := hpc.2
  rw [show ((1 : ℤ) + ((L - 1 : ℕ) : ℤ)) = (L : ℤ) by omega] at hsum
  simp only [Nat.cast_zero, add_zero, hu, h1, hL] at hsum
  -- the left side is the number of defects mod 2
  have hterm : ∀ i ∈ Finset.range (L - 1), u (1 + (i : ℤ)) + u (1 + ((i + 1 : ℕ) : ℤ)) =
      st.openS L (1 + (i : ℤ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hc : IsCheckSite L (1 + (i : ℤ)) := ⟨by omega, by omega⟩
    rw [openS_check _ _ _ hc]
    simp only [hu, RepState.s]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hterm] at hsum
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, p = 1 + (i0 : ℤ) := ⟨(p - 1).toNat, by have := hpc.1; omega⟩
  have hi0r : i0 ∈ Finset.range (L - 1) := by
    rw [Finset.mem_range]; have := hpc.2; omega
  rw [Finset.sum_eq_single_of_mem i0 hi0r] at hsum
  · rw [← hi0] at hsum
    exact hp hsum
  · intro j _ hj
    exact hcon _ (by omega)

section ends

variable (L q qs : ℕ) (E : Finset ℤ)

lemma R_m_out (t : ℕ) (y : ℤ) (hy : ¬ IsCheckSite L y) : (R L q qs E t).m y = false := by
  cases t with
  | zero => rfl
  | succ t => rw [R_succ]; exact step_m_out L q t _ y hy

lemma M_m_out (t : ℕ) (y : ℤ) (hy : ¬ IsCheckSite L y) : (Mst L q qs E t).m y = false := by
  unfold Mst mid
  split_ifs
  · rw [split_m, if_neg hy]
  · exact R_m_out L q qs E t y hy

lemma M_e_ends (hL : 2 ≤ L) (t : ℕ) (h0 : (R L q qs E t).e 1 = 0 ∧ (R L q qs E t).e (L : ℤ) = 0)
    (hd : ∀ y, (R L q qs E t).openS L y ≠ 0 → 2 ≤ y ∧ y ≤ (L : ℤ) - 2) :
    (Mst L q qs E t).e 1 = 0 ∧ (Mst L q qs E t).e (L : ℤ) = 0 := by
  unfold Mst mid
  split_ifs
  · rw [split_e, split_e, h0.1, h0.2]
    have n1 : ¬ (R L q qs E t).openS L 1 = 1 := fun h => by
      have := hd 1 (by rw [h]; decide); omega
    have n2 : ¬ (R L q qs E t).openS L ((L : ℤ) - 1) = 1 := fun h => by
      have := hd _ (by rw [h]; decide); omega
    have n3 : (R L q qs E t).openS L (L : ℤ) = 0 :=
      openS_out L _ _ (fun h => by have := h.2; omega)
    rw [if_neg (by tauto), if_neg (by omega), if_neg (by rw [n3]; simp), if_neg (by tauto)]
    simp
  · exact h0

lemma R_e_ends (hL : 2 ≤ L) : ∀ t, (∀ s, s < t → ∀ y, (R L q qs E s).openS L y ≠ 0 →
    2 ≤ y ∧ y ≤ (L : ℤ) - 2) → (R L q qs E t).e 1 = 0 ∧ (R L q qs E t).e (L : ℤ) = 0 := by
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ t ih =>
    intro hd
    have hM := M_e_ends L q qs E hL t (ih (fun s hs => hd s (by omega))) (hd t (by omega))
    rw [R_succ]
    have hq1 : IsQubitSite L 1 := ⟨le_rfl, by omega⟩
    have hqL : IsQubitSite L (L : ℤ) := ⟨by omega, le_rfl⟩
    rw [step_e _ _ _ _ _ hq1, step_e _ _ _ _ _ hqL, hM.1, hM.2]
    have hm0 := M_m_out L q qs E t (1 - 1) (fun h => by have := h.1; omega)
    have hLc : ¬ IsCheckSite L (L : ℤ) := fun h => by have := h.2; omega
    rw [if_neg (by rw [hm0]; simp), if_neg (by tauto)]
    simp

end ends

/-! ### Descent -/

lemma desc_step (L q t : ℕ) (st : RepState) (hfl : Flood L st)
    (hpar : ∀ p, st.openS L p ≠ 0 → ∃ p', p' ≠ p ∧ st.openS L p' ≠ 0) (B : ℤ)
    (hB : ∀ z, st.openS L z ≠ 0 → z ≤ B) :
    ∀ x, (repOpenStep L q t st).openS L x ≠ 0 → x ≤ B - 1 := by
  intro x hx
  have hxc := check_of_openS L hx
  rcases ca_origin L q t st x hxc hx with ⟨h1, hnm⟩ | ⟨_, h1, _⟩
  · obtain ⟨p', hp'x, hp'⟩ := hpar x (by rw [h1]; decide)
    rcases lt_or_gt_of_ne hp'x with hlt | hgt
    · exfalso
      apply hnm
      have hp'c := check_of_openS L hp'
      refine ⟨hxc, h1, hfl p' x (x - 1) hp' (by rw [h1]; decide) (by omega) (by omega)
        ⟨by have := hp'c.1; omega, by have := hxc.2; omega⟩⟩
    · have := hB p' hp'; omega
  · have := hB (x + 1) (by rw [h1]; decide); omega

section desc

variable (L q qs : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)

lemma R_E : ∀ t, (R L q qs E t).E = finIndicator E := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [R_succ, step_E]
    unfold Mst mid
    split_ifs
    · rw [split_E]; exact ih
    · exact ih

include hE in
lemma descent (hq : 0 < q) (hqs : 0 < qs) (hL : 2 ≤ L) (hlo : 2 ≤ lo) (hhi : hi ≤ (L : ℤ) - 1)
    (T : ℕ) (hT1 : 1 ≤ T)
    (hT : hi + (((T + qs - 1) / qs : ℕ) : ℤ) ≤
      lo - 2 + (((T - 1) / q : ℕ) : ℤ) - (((T - 1) / qs : ℕ) : ℤ))
    (Δ : ℕ) (hint : 2 ≤ lo - 1 - (nsp qs (T + Δ) : ℤ) ∧ hi + (nsp qs (T + Δ) : ℤ) ≤ (L : ℤ) - 2) :
    ∀ k, k ≤ Δ → ∀ x, (R L q qs E (T + k)).openS L x ≠ 0 →
      x ≤ hi + (nsp qs (T + k) : ℤ) - k := by
  have hmono : ∀ a b, a ≤ b → nsp qs a ≤ nsp qs b := by
    intro a b hab
    unfold nsp cnt
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hab))
  -- defects stay away from the boundary
  have hin : ∀ s, s ≤ T + Δ → ∀ y, (R L q qs E s).openS L y ≠ 0 → 2 ≤ y ∧ y ≤ (L : ℤ) - 2 := by
    intro s hs y hy
    have h1 := (lb_inv L q qs E lo hi hE s).1 y hy
    have h2 := ub_inv L q qs E lo hi hE s y hy
    have h3 := hmono s (T + Δ) hs
    constructor <;> push_cast at * <;> omega
  intro k
  induction k with
  | zero => intro _ x hx; have := ub_inv L q qs E lo hi hE (T + 0) x hx; push_cast; omega
  | succ k ih =>
    intro hk x hx
    set t := T + k with ht
    have hfl := flood_mid L q qs E t (flood_all L q qs E lo hi hE hq hqs T hT1 hT t (by omega))
    have hends := M_e_ends L q qs E hL t
      (R_e_ends L q qs E hL t (fun s hs => hin s (by omega))) (hin t (by omega))
    have hEM : (Mst L q qs E t).E = finIndicator E := by
      unfold Mst mid; split_ifs
      · rw [split_E]; exact R_E L q qs E t
      · exact R_E L q qs E t
    have hE1 : finIndicator E 1 = 0 := by
      unfold finIndicator; rw [if_neg]; intro h; have := hE 1 h; omega
    have hEL : finIndicator E (L : ℤ) = 0 := by
      unfold finIndicator; rw [if_neg]; intro h; have := hE _ h; omega
    have hpar := parity L (Mst L q qs E t) (by rw [hEM, hE1, hends.1]; ring)
      (by rw [hEM, hEL, hends.2]; ring)
    have hn := nsp_succ qs t
    have hB : ∀ z, (Mst L q qs E t).openS L z ≠ 0 →
        z ≤ hi + (nsp qs (t + 1) : ℤ) - k := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := mid_defect L q qs E t z hz
      have := ih (by omega) y hy
      rcases hyz with h | ⟨hs, h | h⟩ <;> simp only [hn] at * <;> split_ifs at * <;> push_cast at * <;> omega
    rw [show T + (k + 1) = t + 1 by omega, R_succ] at hx
    have := desc_step L q t _ hfl hpar _ hB x hx
    rw [show T + (k + 1) = t + 1 by omega]
    push_cast
    omega

end desc

/-! ### Drains near the boundaries -/

section drain

variable (L q qs : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)

include hE in
lemma left_drain (hhi : hi ≤ (L : ℤ) / 2) :
    ∀ t, ∀ y, (R L q qs E t).openS L y ≠ 0 → y ≤ hi - nsp qs t := by
  intro t
  induction t with
  | zero =>
    intro y hy
    have := ub_inv L q qs E lo hi hE 0 y hy
    simpa [nsp, cnt] using this
  | succ t ih =>
    have hn := nsp_succ qs t
    have hM : ∀ z, (Mst L q qs E t).openS L z ≠ 0 → z ≤ hi - nsp qs (t + 1) := by
      intro z hz
      have hzc := check_of_openS L hz
      unfold Mst mid at hz
      by_cases hs : t % qs = 0
      · rw [if_pos hs] at hz
        rcases split_origin L _ z hzc hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := ih (z + 1) (by rw [h2]; exact hz)
          rw [hn, if_pos hs]; push_cast; omega
        · have := ih (z - 1) (by rw [h2]; exact hz)
          have := (lb_inv L q qs E lo hi hE t).1 (z - 1) (by rw [h2]; exact hz)
          omega
      · rw [if_neg hs] at hz
        have := ih z hz
        rw [hn, if_neg hs]; simpa using this
    intro x hx
    have hxc := check_of_openS L hx
    rw [R_succ] at hx
    rcases ca_origin L q t _ x hxc hx with ⟨h1, _⟩ | ⟨_, h1, _⟩
    · exact hM x (by rw [h1]; decide)
    · have := hM (x + 1) (by rw [h1]; decide); omega

include hE in
lemma right_drain (hlo : (L : ℤ) / 2 + 3 ≤ lo) :
    ∀ t, (∀ y, (R L q qs E t).openS L y ≠ 0 → lo - 1 + nsp qs t ≤ y) ∧
      (∀ y, (R L q qs E t).m y = true → lo - 1 + nsp qs t ≤ y) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have := (lb_inv L q qs E lo hi hE 0).1 y hy
      simpa [nsp, cnt] using this
    · simp [R, repOpenRunFrom, RepState.init] at hy
  | succ t ih =>
    obtain ⟨ihd, ihm⟩ := ih
    have hn := nsp_succ qs t
    have hge : (L : ℤ) / 2 + 2 ≤ lo - 1 + nsp qs t := by omega
    have hMd : ∀ z, (Mst L q qs E t).openS L z ≠ 0 → lo - 1 + nsp qs (t + 1) ≤ z := by
      intro z hz
      have hzc := check_of_openS L hz
      unfold Mst mid at hz
      by_cases hs : t % qs = 0
      · rw [if_pos hs] at hz
        rcases split_origin L _ z hzc hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := ihd (z + 1) (by rw [h2]; exact hz); omega
        · have := ihd (z - 1) (by rw [h2]; exact hz)
          rw [hn, if_pos hs]; push_cast; omega
      · rw [if_neg hs] at hz
        have := ihd z hz
        rw [hn, if_neg hs]; simpa using this
    have hMm : ∀ z, (Mst L q qs E t).m z = true → lo - 1 + nsp qs (t + 1) ≤ z := by
      intro z hz
      unfold Mst mid at hz
      by_cases hs : t % qs = 0
      · rw [if_pos hs, split_m] at hz
        split_ifs at hz with h0 h1 h2 h3
        · have := ihm _ hz; omega
        · have := ihm _ hz; omega
        · have := ihm _ hz; omega
        · have := ihm _ hz
          rw [hn, if_pos hs]; push_cast; omega
      · rw [if_neg hs] at hz
        have := ihm z hz
        rw [hn, if_neg hs]; simpa using this
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hxc := check_of_openS L hx
      rw [R_succ] at hx
      rcases ca_origin L q t _ x hxc hx with ⟨h1, _⟩ | ⟨_, _, h2⟩
      · exact hMd x (by rw [h1]; decide)
      · rw [add_sub_cancel_right] at h2; exact hMm x h2
    · rw [R_succ] at hx
      obtain ⟨_, h | ⟨_, _, h⟩ | h⟩ := step_m_cases L q t _ x hx
      · exact hMd x (by rw [h]; decide)
      · exact hMm x h
      · have := hMm _ h; omega

end drain

/-! ### After the defects are gone -/

section quiet

variable (L q qs : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)

lemma quiet_step (t : ℕ) (h : ∀ y, (R L q qs E t).openS L y = 0) :
    (∀ y, (R L q qs E (t + 1)).openS L y = 0) ∧ (R L q qs E (t + 1)).e = (R L q qs E t).e := by
  have hM : ∀ y, (Mst L q qs E t).openS L y = 0 := by
    intro y
    by_contra hy
    obtain ⟨z, hz, _⟩ := mid_defect L q qs E t y hy
    exact hz (h z)
  have hMe : (Mst L q qs E t).e = (R L q qs E t).e := by
    unfold Mst mid
    split_ifs
    · funext y
      rw [split_e, if_neg (by rw [h y]; simp), if_neg (by rw [h (y - 1)]; simp)]
      ring
    · rfl
  constructor
  · intro y
    by_contra hy
    have hyc := check_of_openS L hy
    rw [R_succ] at hy
    rcases ca_origin L q t _ y hyc hy with ⟨h1, _⟩ | ⟨_, h1, _⟩
    · rw [hM y] at h1; exact absurd h1 (by decide)
    · rw [hM (y + 1)] at h1; exact absurd h1 (by decide)
  · rw [R_succ, ← hMe]
    funext y
    by_cases hy : IsQubitSite L y
    · rw [step_e _ _ _ _ _ hy, if_neg (by rw [hM y]; simp)]; ring
    · rw [step_e_out _ _ _ _ _ hy]
      -- corrections vanish off the qubits
      have : ∀ s, (R L q qs E s).e y = 0 := by
        intro s
        cases s with
        | zero => rfl
        | succ s => rw [R_succ]; exact step_e_out _ _ _ _ _ hy
      rw [hMe, this]

lemma quiet_all (t : ℕ) (h : ∀ y, (R L q qs E t).openS L y = 0) :
    ∀ k, (∀ y, (R L q qs E (t + k)).openS L y = 0) ∧ (R L q qs E (t + k)).e = (R L q qs E t).e := by
  intro k
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    have := quiet_step L q qs E (t + k) ih.1
    rw [show t + (k + 1) = t + k + 1 by ring]
    exact ⟨this.1, this.2.trans ih.2⟩

include hE in
lemma e_bound : ∀ t, ∀ y, (R L q qs E t).e y ≠ 0 →
    lo - 2 - nsp qs t ≤ y ∧ y ≤ hi + 1 + nsp qs t := by
  intro t
  induction t with
  | zero => intro y hy; exact absurd rfl hy
  | succ t ih =>
    have hn := nsp_succ qs t
    have hMe : ∀ y, (Mst L q qs E t).e y ≠ 0 →
        lo - 2 - nsp qs (t + 1) ≤ y ∧ y ≤ hi + 1 + nsp qs (t + 1) := by
      intro y hy
      unfold Mst mid at hy
      by_cases hs : t % qs = 0
      · rw [if_pos hs, split_e] at hy
        by_cases h1 : 1 ≤ y ∧ y ≤ (L : ℤ) / 2 ∧ (R L q qs E t).openS L y = 1
        · have a1 := (lb_inv L q qs E lo hi hE t).1 y (by rw [h1.2.2]; decide)
          have a2 := ub_inv L q qs E lo hi hE t y (by rw [h1.2.2]; decide)
          rw [hn, if_pos hs]; push_cast; omega
        · by_cases h2 : (L : ℤ) / 2 + 2 ≤ y ∧ y ≤ (L : ℤ) ∧ (R L q qs E t).openS L (y - 1) = 1
          · have a1 := (lb_inv L q qs E lo hi hE t).1 (y - 1) (by rw [h2.2.2]; decide)
            have a2 := ub_inv L q qs E lo hi hE t (y - 1) (by rw [h2.2.2]; decide)
            rw [hn, if_pos hs]; push_cast; omega
          · rw [if_neg h1, if_neg h2, add_zero, add_zero] at hy
            have := ih y hy
            rw [hn, if_pos hs]; push_cast; omega
      · rw [if_neg hs] at hy
        have := ih y hy
        rw [hn, if_neg hs]; simpa using this
    intro y hy
    rw [R_succ] at hy
    by_cases hq : IsQubitSite L y
    · rw [step_e _ _ _ _ _ hq] at hy
      by_cases hm : IsCheckSite L y ∧ ((Mst L q qs E t).openS L y = 1 ∧
          (Mst L q qs E t).m (y - 1) = true)
      · obtain ⟨z, hz, hyz⟩ := mid_defect L q qs E t y (by rw [hm.2.1]; decide)
        have a1 := (lb_inv L q qs E lo hi hE t).1 z hz
        have a2 := ub_inv L q qs E lo hi hE t z hz
        rcases hyz with h | ⟨hs, h | h⟩ <;> simp only [hn] at * <;> split_ifs at * <;>
          push_cast at * <;> omega
      · rw [if_neg hm, add_zero] at hy
        exact hMe y hy
    · rw [step_e_out _ _ _ _ _ hq] at hy; exact absurd rfl hy

end quiet

/-! ### All defects vanish in linear time -/

section vanish

variable (L q qs : ℕ) (E : Finset ℤ) (lo hi : ℤ) (hE : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi)

lemma nsp_ge (hqs : 0 < qs) (t : ℕ) : t / qs ≤ nsp qs t := by
  rw [nsp, cnt_eq qs t hqs]; exact Nat.div_le_div_right (by omega)

lemma nsp_le (hqs : 0 < qs) (t : ℕ) : nsp qs t ≤ t / qs + 1 := by
  rw [nsp, cnt_eq qs t hqs]
  calc (t + qs - 1) / qs ≤ (t + qs) / qs := Nat.div_le_div_right (by omega)
    _ = t / qs + 1 := Nat.add_div_right t hqs

include hE in
lemma vanish_B (hqs : 0 < qs) (K : ℕ) (hhi : hi + 3 ≤ ((q + 5) * K + 3 : ℕ))
    (hsize : (((q + 5) * K + 3 : ℕ) : ℤ) ≤ (L : ℤ) / 2) :
    ∀ y, (R L q qs E (qs * ((q + 5) * K + 3))).openS L y = 0 := by
  intro y
  by_contra hy
  have h1 := left_drain L q qs E lo hi hE (by omega) _ y hy
  have h2 := nsp_ge qs hqs (qs * ((q + 5) * K + 3))
  rw [Nat.mul_div_cancel_left _ hqs] at h2
  have h3 := (check_of_openS L hy).1
  have : (((q + 5) * K + 3 : ℕ) : ℤ) ≤ (nsp qs (qs * ((q + 5) * K + 3)) : ℤ) := by exact_mod_cast h2
  omega

include hE in
lemma vanish_C (hqs : 0 < qs) (K : ℕ) (hlo : (L : ℤ) + 2 ≤ lo + ((q + 5) * K : ℕ))
    (hsize : (((q + 5) * K + 3 : ℕ) : ℤ) ≤ (L : ℤ) / 2) :
    ∀ y, (R L q qs E (qs * ((q + 5) * K + 3))).openS L y = 0 := by
  intro y
  by_contra hy
  have h1 := (right_drain L q qs E lo hi hE (by push_cast at *; omega) _).1 y hy
  have h2 := nsp_ge qs hqs (qs * ((q + 5) * K + 3))
  rw [Nat.mul_div_cancel_left _ hqs] at h2
  have h3 := (check_of_openS L hy).2
  have : (((q + 5) * K + 3 : ℕ) : ℤ) ≤ (nsp qs (qs * ((q + 5) * K + 3)) : ℤ) := by exact_mod_cast h2
  push_cast at *
  omega

include hE in
lemma vanish_A (hq : 2 ≤ q) (hqs : 2 * q < qs) (K : ℕ) (hK : hi - lo + 4 ≤ (K : ℤ))
    (hlohi : lo ≤ hi)
    (hL : 2 ≤ L) (hlo : (((q + 4) * K : ℕ) : ℤ) + 3 ≤ lo)
    (hhi : hi + (((q + 4) * K : ℕ) : ℤ) ≤ (L : ℤ) - 2) :
    ∀ y, (R L q qs E (q * qs * K + 5 * (q + 1) * K)).openS L y = 0 := by
  have hq0 : 0 < q := by omega
  have hqs0 : 0 < qs := by omega
  have hK1 : 1 ≤ K := by omega
  set T := q * qs * K with hTdef
  set Δ := 5 * (q + 1) * K with hΔ
  -- division estimates
  have d1 : (T + qs - 1) / qs ≤ q * K := by
    rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hqs0]
    have : T = (q * K) * qs := by rw [hTdef]; ring
    rw [this, Nat.add_mul, one_mul]; omega
  have d2 : qs * K - 1 ≤ (T - 1) / q := by
    rw [Nat.le_div_iff_mul_le hq0]
    have : T = (qs * K) * q := by rw [hTdef]; ring
    rw [this]
    have h1 : 1 ≤ qs * K := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (qs * K - 1) * q + q = qs * K * q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    omega
  have d3 : (T - 1) / qs ≤ q * K := by
    calc (T - 1) / qs ≤ T / qs := Nat.div_le_div_right (by omega)
      _ = q * K := by rw [hTdef, show q * qs * K = (q * K) * qs by ring, Nat.mul_div_cancel _ hqs0]
  have d4 : nsp qs (T + Δ) ≤ (q + 4) * K := by
    have h1 := nsp_le qs hqs0 (T + Δ)
    have h2 : (T + Δ) / qs < (q + 4) * K := by
      rw [Nat.div_lt_iff_lt_mul hqs0, hTdef, hΔ]
      nlinarith
    omega
  have hqsK : (2 * q + 1) * K ≤ qs * K := Nat.mul_le_mul_right K (by omega)
  have hTpos : 1 ≤ T := by rw [hTdef]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hT : hi + (((T + qs - 1) / qs : ℕ) : ℤ) ≤
      lo - 2 + (((T - 1) / q : ℕ) : ℤ) - (((T - 1) / qs : ℕ) : ℤ) := by
    have e1 : ((qs * K - 1 : ℕ) : ℤ) = ((qs * K : ℕ) : ℤ) - 1 := by
      have : 1 ≤ qs * K := by nlinarith
      push_cast [Nat.cast_sub this]; ring
    have c1 : (((T + qs - 1) / qs : ℕ) : ℤ) ≤ ((q * K : ℕ) : ℤ) := by exact_mod_cast d1
    have c2 : ((qs * K - 1 : ℕ) : ℤ) ≤ (((T - 1) / q : ℕ) : ℤ) := by exact_mod_cast d2
    have c3 : (((T - 1) / qs : ℕ) : ℤ) ≤ ((q * K : ℕ) : ℤ) := by exact_mod_cast d3
    have c4 : (((2 * q + 1) * K : ℕ) : ℤ) ≤ ((qs * K : ℕ) : ℤ) := by exact_mod_cast hqsK
    push_cast at c1 c2 c3 c4 e1 ⊢
    nlinarith
  have hint : 2 ≤ lo - 1 - (nsp qs (T + Δ) : ℤ) ∧ hi + (nsp qs (T + Δ) : ℤ) ≤ (L : ℤ) - 2 := by
    have : (nsp qs (T + Δ) : ℤ) ≤ (((q + 4) * K : ℕ) : ℤ) := by exact_mod_cast d4
    constructor <;> omega
  have hdesc := descent L q qs E lo hi hE hq0 hqs0 hL (by omega) (by omega) T hTpos hT Δ hint Δ le_rfl
  intro y
  by_contra hy
  have h1 := hdesc y hy
  have h2 := (lb_inv L q qs E lo hi hE (T + Δ)).1 y hy
  have h3 : (nsp qs (T + Δ) : ℤ) ≤ (((q + 4) * K : ℕ) : ℤ) := by exact_mod_cast d4
  have h4 : ((Δ : ℕ) : ℤ) = 5 * ((q : ℤ) + 1) * K := by rw [hΔ]; push_cast; ring
  push_cast at h3
  have h5 : (3 : ℤ) * K ≤ 3 * (q : ℤ) * K - 3 * K := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith
  nlinarith

include hE in
lemma vanish (hq : 2 ≤ q) (hqs : 2 * q < qs) (K : ℕ) (hK : hi - lo + 4 ≤ (K : ℤ))
    (hlohi : lo ≤ hi) (hlo1 : 1 ≤ lo) (hhiL : hi ≤ (L : ℤ)) (hL : 2 ≤ L)
    (hsize : (((q + 5) * K + 3 : ℕ) : ℤ) ≤ (L : ℤ) / 2) :
    ∃ t, t ≤ q * qs * K + 5 * (q + 1) * K + qs * ((q + 5) * K + 3) ∧
      ∀ y, (R L q qs E t).openS L y = 0 := by
  have hqs0 : 0 < qs := by omega
  push_cast at hsize
  by_cases hA : (((q + 4) * K : ℕ) : ℤ) + 3 ≤ lo ∧ hi + (((q + 4) * K : ℕ) : ℤ) ≤ (L : ℤ) - 2
  · exact ⟨_, by omega, vanish_A L q qs E lo hi hE hq hqs K hK hlohi hL hA.1 hA.2⟩
  · refine ⟨qs * ((q + 5) * K + 3), by omega, ?_⟩
    push_cast at hA
    by_cases hB : lo < ((q : ℤ) + 4) * K + 3
    · exact vanish_B L q qs E lo hi hE hqs0 K (by push_cast; nlinarith) (by push_cast; linarith)
    · have hC : (L : ℤ) + 2 ≤ lo + (((q + 5) * K : ℕ) : ℤ) := by
        push_cast
        have : ¬ (hi + ((q : ℤ) + 4) * K ≤ (L : ℤ) - 2) := fun h => hA ⟨by linarith, h⟩
        nlinarith
      exact vanish_C L q qs E lo hi hE hqs0 K hC (by push_cast; linarith)

end vanish

/-! ### Linear message erosion -/

section msg

variable (L q qs : ℕ)

lemma runFrom_succ (st : RepState) (t0 t : ℕ) (ht : t0 ≤ t) :
    repOpenRunFrom L q qs st t0 (t + 1) = repOpenStep L q t (mid L qs t (repOpenRunFrom L q qs st t0 t)) := by
  simp only [repOpenRunFrom, repOpenFullStep, mid]
  rw [if_neg (by omega)]

lemma runFrom_le (st : RepState) (t0 t : ℕ) (ht : t ≤ t0) : repOpenRunFrom L q qs st t0 t = st := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [repOpenRunFrom]; rw [if_pos (by omega)]

/-- message support bounds when the syndrome stays trivial -/
lemma msg_bounds (st : RepState) (t0 : ℕ) (lo hi : ℤ)
    (hs : ∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).openS L y = 0)
    (hm : ∀ y, st.m y = true → lo ≤ y ∧ y ≤ hi) :
    ∀ k : ℕ, ∀ y, (repOpenRunFrom L q qs st t0 (t0 + k)).m y = true →
      lo + k - ((cnt qs (t0 + k) : ℤ) - cnt qs t0) ≤ y ∧
      y ≤ hi + ((cnt qs (t0 + k) : ℤ) - cnt qs t0) + ((cnt q (t0 + k) : ℤ) - cnt q t0) := by
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [add_zero, runFrom_le L q qs st t0 t0 le_rfl] at hy
    have := hm y hy
    simp only [add_zero, sub_self, Nat.cast_zero]
    omega
  | succ k ih =>
    intro y hy
    set t := t0 + k with ht
    rw [show t0 + (k + 1) = t + 1 by omega, runFrom_succ L q qs st t0 t (by omega)] at hy
    set A := repOpenRunFrom L q qs st t0 t with hA
    have hsA := hs t (by omega)
    have hc1 := cnt_succ qs t
    have hc2 := cnt_succ q t
    -- the mid-state
    have hMs : ∀ z, (mid L qs t A).openS L z = 0 := by
      intro z
      unfold mid
      split_ifs
      · by_cases hz : IsCheckSite L z
        · rw [split_s L A z hz]; split_ifs <;> first | rfl | exact hsA _
        · exact openS_out L _ z hz
      · exact hsA z
    have hMm : ∀ z, (mid L qs t A).m z = true →
        lo + k - ((cnt qs t : ℤ) - cnt qs t0) - (if t % qs = 0 then 1 else 0) ≤ z ∧
        z ≤ hi + ((cnt qs t : ℤ) - cnt qs t0) + ((cnt q t : ℤ) - cnt q t0) +
          (if t % qs = 0 then 1 else 0) := by
      intro z hz
      unfold mid at hz
      by_cases hsp : t % qs = 0
      · rw [if_pos hsp, split_m] at hz
        rw [if_pos hsp]
        split_ifs at hz with h0 h1 h2 h3
        · have := ih _ hz; omega
        · have := ih _ hz; omega
        · have := ih _ hz; omega
        · have := ih _ hz; omega
      · rw [if_neg hsp] at hz
        rw [if_neg hsp]
        have := ih z hz; omega
    have hy' := hy
    obtain ⟨hyc, h | ⟨_, h, _⟩ | h⟩ := step_m_cases L q t _ y hy
    · rw [hMs y] at h; exact absurd h (by decide)
    · rw [hMs (y + 1)] at h; exact absurd h (by decide)
    · have h1 := hMm (y - 1) h
      -- upper bound: without growth the message must already be present
      have hup : y ≤ hi + ((cnt qs t : ℤ) - cnt qs t0) + ((cnt q t : ℤ) - cnt q t0) +
          (if t % qs = 0 then 1 else 0) + (if t % q = 0 then 1 else 0) := by
        by_cases hgq : t % q = 0
        · rw [if_pos hgq]; omega
        · rw [if_neg hgq]
          rcases (step_m_iff L q t _ y hyc).1 hy' with h2 | ⟨_, h2, _⟩ | h2 | h2
          · rw [hMs y] at h2; exact absurd h2 (by decide)
          · rw [hMs (y + 1)] at h2; exact absurd h2 (by decide)
          · exact absurd h2.2.2.1 hgq
          · have := hMm y h2.2.1; omega
      rw [show t0 + (k + 1) = t + 1 by omega, hc1, hc2]
      push_cast
      split_ifs at h1 hup ⊢ <;> push_cast at * <;> omega

end msg

lemma nsp_mono (qs a b : ℕ) (hab : a ≤ b) : nsp qs a ≤ nsp qs b := by
  unfold nsp cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hab))

/-! ### Part 1 in real form -/

lemma part1 (q qs : ℕ) (hq : 2 ≤ q) (hqs : 2 * q < qs) (L : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (hrL : 2 * r ≤ 1 / (12 * ((q : ℝ) + 6)) * L) (x : ℤ) (E : Finset ℤ)
    (hE : ∀ y ∈ E, IsQubitSite L y ∧ (|y - x| : ℝ) ≤ r) :
    let a : ℝ := 12 * q * qs + 30 * q + 33 * qs + 34
    (∃ t : ℕ, (t : ℝ) ≤ a * r ∧
      ∀ y, (repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).openS L y = 0) ∧
    ∀ t : ℕ, ∀ y : ℤ,
      ((repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).e y ≠ 0 →
        (|y - x| : ℝ) ≤ a * r) ∧
      ((repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).openS L y ≠ 0 →
        (|y - x| : ℝ) ≤ a * r) := by
  intro a
  set R' : ℕ := ⌊r⌋₊ with hR'
  have hR1 : 1 ≤ R' := Nat.le_floor (by simpa using hr)
  have hRr : (R' : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqs0 : 0 < qs := by omega
  have hapos : (0 : ℝ) ≤ a := by positivity
  set lo : ℤ := max 1 (x - R') with hlo
  set hi : ℤ := min (L : ℤ) (x + R') with hhi
  have hEb : ∀ y ∈ E, lo ≤ y ∧ y ≤ hi := by
    intro y hy
    obtain ⟨hq1, hd⟩ := hE y hy
    have h1 : ((y - x).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact hd
    have h2 : (y - x).natAbs ≤ R' := Nat.le_floor h1
    have := hq1.1; have := hq1.2
    constructor
    · rw [hlo]; apply max_le <;> omega
    · rw [hhi]; apply le_min <;> omega
  show (∃ t : ℕ, (t : ℝ) ≤ a * r ∧ ∀ y, (R L q qs E t).openS L y = 0) ∧
    ∀ t : ℕ, ∀ y : ℤ, ((R L q qs E t).e y ≠ 0 → (|y - x| : ℝ) ≤ a * r) ∧
      ((R L q qs E t).openS L y ≠ 0 → (|y - x| : ℝ) ≤ a * r)
  -- the bound transferring integer distances
  have hcast : ∀ y : ℤ, ∀ n : ℕ, |y - x| ≤ n → (n : ℝ) ≤ a * r → (|y - x| : ℝ) ≤ a * r := by
    intro y n h1 h2
    have : (|y - x| : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  by_cases hEe : E = ∅
  · -- no errors at all
    have h0 : ∀ y, (R L q qs E 0).openS L y = 0 := by
      intro y; by_contra hy
      rcases init_defect L q qs E y hy with h | h <;> simp [hEe] at h
    have hq := quiet_all L q qs E 0 h0
    refine ⟨⟨0, by simp; positivity, h0⟩, fun t y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · have := (hq t).2
      rw [zero_add] at this
      rw [this] at hy
      exact absurd rfl hy
    · have := (hq t).1 y
      rw [zero_add] at this
      exact absurd this hy
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.2 hEe
    have hlohi : lo ≤ hi := le_trans (hEb y0 hy0).1 (hEb y0 hy0).2
    set K : ℕ := 2 * R' + 4 with hK
    have hK6 : (K : ℝ) ≤ 6 * R' := by
      have : (1 : ℝ) ≤ R' := by exact_mod_cast hR1
      rw [hK]; push_cast; linarith
    have h24 : 24 * ((q : ℝ) + 6) * r ≤ L := by
      have h := hrL
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
      linarith
    have hsizeR : (4 * ((q + 5) * K + 3 : ℕ) : ℝ) ≤ L := by
      push_cast
      have : (1 : ℝ) ≤ R' := by exact_mod_cast hR1
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      rw [hK]; push_cast
      nlinarith
    have hsizeN : 4 * ((q + 5) * K + 3) ≤ L := by exact_mod_cast hsizeR
    have hsize : (((q + 5) * K + 3 : ℕ) : ℤ) ≤ (L : ℤ) / 2 := by omega
    have hL2 : 2 ≤ L := by omega
    obtain ⟨tv, htv, hv⟩ := vanish L q qs E lo hi hEb hq hqs K (by omega) hlohi
      (by rw [hlo]; exact le_max_left _ _) (by rw [hhi]; exact min_le_left _ _) hL2 hsize
    -- time bound
    have hTfin : ((q * qs * K + 5 * (q + 1) * K + qs * ((q + 5) * K + 3) : ℕ) : ℝ) ≤
        (12 * q * qs + 30 * q + 33 * qs + 30) * r := by
      push_cast
      have : (1 : ℝ) ≤ R' := by exact_mod_cast hR1
      have hqs1 : (0 : ℝ) ≤ qs := Nat.cast_nonneg _
      have hKr : (K : ℝ) ≤ 6 * r := by linarith
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have hqsr : (qs : ℝ) * 3 ≤ qs * 3 * r := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hKr (by positivity : (0 : ℝ) ≤ q * qs),
        mul_le_mul_of_nonneg_left hKr (by positivity : (0 : ℝ) ≤ q + 1),
        mul_le_mul_of_nonneg_left hKr (by positivity : (0 : ℝ) ≤ qs * (q + 5))]
    have htvR : (tv : ℝ) ≤ (12 * q * qs + 30 * q + 33 * qs + 30) * r := by
      have : (tv : ℝ) ≤ ((q * qs * K + 5 * (q + 1) * K + qs * ((q + 5) * K + 3) : ℕ) : ℝ) := by
        exact_mod_cast htv
      linarith
    have hRa : (R' : ℝ) + 3 + tv ≤ a * r := by
      have : (1 : ℝ) ≤ R' := by exact_mod_cast hR1
      show (R' : ℝ) + 3 + tv ≤ (12 * q * qs + 30 * q + 33 * qs + 34) * r
      nlinarith
    refine ⟨⟨tv, by linarith, hv⟩, ?_⟩
    -- support bounds at times up to `tv`
    have hns : ∀ t, t ≤ tv → nsp qs t ≤ tv + 1 := by
      intro t ht
      have := nsp_mono qs t tv ht
      have := nsp_le qs hqs0 tv
      have : tv / qs ≤ tv := Nat.div_le_self _ _
      omega
    have hlox : x - R' ≤ lo := by rw [hlo]; exact le_max_right _ _
    have hhix : hi ≤ x + R' := by rw [hhi]; exact min_le_right _ _
    have early : ∀ t, t ≤ tv → ∀ y, ((R L q qs E t).e y ≠ 0 → (|y - x| : ℝ) ≤ a * r) ∧
        ((R L q qs E t).openS L y ≠ 0 → (|y - x| : ℝ) ≤ a * r) := by
      intro t ht y
      have hn := hns t ht
      constructor
      · intro hy
        have hb := e_bound L q qs E lo hi hEb t y hy
        apply hcast y (R' + 3 + tv) (by push_cast; rw [abs_le]; constructor <;> omega)
        push_cast; linarith
      · intro hy
        have hb1 := (lb_inv L q qs E lo hi hEb t).1 y hy
        have hb2 := ub_inv L q qs E lo hi hEb t y hy
        apply hcast y (R' + 3 + tv) (by push_cast; rw [abs_le]; constructor <;> omega)
        push_cast; linarith
    intro t y
    by_cases ht : t ≤ tv
    · exact early t ht y
    · obtain ⟨k, rfl⟩ : ∃ k, t = tv + k := ⟨t - tv, by omega⟩
      have hq' := quiet_all L q qs E tv hv k
      constructor
      · intro hy
        rw [hq'.2] at hy
        exact (early tv le_rfl y).1 hy
      · intro hy
        exact absurd (hq'.1 y) hy

lemma cnt_diff_le (m t0 k : ℕ) (hm : 0 < m) :
    cnt m (t0 + k) ≤ cnt m t0 + k / m + 1 ∧ cnt m t0 ≤ cnt m (t0 + k) := by
  constructor
  · rw [cnt_eq m _ hm, cnt_eq m _ hm]
    have h1 := Nat.div_add_mod (t0 + m - 1) m
    have h2 := Nat.div_add_mod k m
    have h3 := Nat.mod_lt (t0 + m - 1) hm
    have h4 := Nat.mod_lt k hm
    rw [show t0 + k + m - 1 = (t0 + m - 1) + k by omega]
    have : (t0 + m - 1 + k) / m < (t0 + m - 1) / m + k / m + 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have : ((t0 + m - 1) / m + k / m + 2) * m = m * ((t0 + m - 1) / m) + m * (k / m) + 2 * m := by
        ring
      rw [this]
      omega
    omega
  · unfold cnt
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega)))

lemma part2 (q qs : ℕ) (hq : 2 ≤ q) (hqs : 2 * q < qs) (hrate : 1 / (q : ℝ) + 2 / qs < 1)
    (L : ℕ) (t0 : ℕ) (r : ℝ) (hr : 1 ≤ r) (x0 : ℤ) (st : RepState)
    (hs : ∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).openS L y = 0)
    (hm : ∀ y, st.m y = true → (|y - x0| : ℝ) ≤ r) :
    let b : ℝ := 3 + 6 / (1 - 1 / (q : ℝ) - 2 / qs)
    (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).m y = false) ∧
    ∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).m y = true → (|y - x0| : ℝ) ≤ b * r := by
  intro b
  set ε : ℝ := 1 - 1 / (q : ℝ) - 2 / qs with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hq0 : 0 < q := by omega
  have hqs0 : 0 < qs := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqsR : (0 : ℝ) < qs := by exact_mod_cast hqs0
  set R' : ℕ := ⌊r⌋₊ with hR'
  have hRr : (R' : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hmb : ∀ y, st.m y = true → x0 - R' ≤ y ∧ y ≤ x0 + R' := by
    intro y hy
    have h1 : ((y - x0).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact hm y hy
    have h2 : (y - x0).natAbs ≤ R' := Nat.le_floor h1
    constructor <;> omega
  have hb := msg_bounds L q qs st t0 (x0 - R') (x0 + R') hs hmb
  -- the key estimate at relative time `k`
  have key : ∀ k : ℕ, ∀ y, (repOpenRunFrom L q qs st t0 (t0 + k)).m y = true →
      (k : ℝ) < 6 / ε * r ∧ (|y - x0| : ℝ) ≤ b * r := by
    intro k y hy
    obtain ⟨h1, h2⟩ := hb k y hy
    obtain ⟨c1, c1'⟩ := cnt_diff_le qs t0 k hqs0
    obtain ⟨c2, c2'⟩ := cnt_diff_le q t0 k hq0
    have e1 : ((k / qs : ℕ) : ℝ) ≤ (k : ℝ) / qs := Nat.cast_div_le
    have e2 : ((k / q : ℕ) : ℝ) ≤ (k : ℝ) / q := Nat.cast_div_le
    obtain ⟨S, hS⟩ : ∃ S : ℤ, S = (cnt qs (t0 + k) : ℤ) - cnt qs t0 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : ℤ, G = (cnt q (t0 + k) : ℤ) - cnt q t0 := ⟨_, rfl⟩
    rw [← hS, ← hG] at h2
    rw [← hS] at h1
    have hS1 : (S : ℝ) ≤ (k : ℝ) / qs + 1 := by
      have h0 : S ≤ ((k / qs : ℕ) : ℤ) + 1 := by rw [hS]; omega
      have : ((S : ℤ) : ℝ) ≤ ((((k / qs : ℕ) : ℤ) + 1 : ℤ) : ℝ) := Int.cast_le.mpr h0
      rw [Int.cast_add, Int.cast_one, Int.cast_natCast] at this
      linarith
    have hG1 : (G : ℝ) ≤ (k : ℝ) / q + 1 := by
      have h0 : G ≤ ((k / q : ℕ) : ℤ) + 1 := by rw [hG]; omega
      have : ((G : ℤ) : ℝ) ≤ ((((k / q : ℕ) : ℤ) + 1 : ℤ) : ℝ) := Int.cast_le.mpr h0
      rw [Int.cast_add, Int.cast_one, Int.cast_natCast] at this
      linarith
    have h1R : ((x0 - R' + k - S : ℤ) : ℝ) ≤ y := by exact_mod_cast h1
    have h2R : (y : ℝ) ≤ ((x0 + R' + S + G : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1R h2R
    have hkε : (k : ℝ) * ε = k - k / q - 2 * (k / qs) := by rw [hε]; ring
    have hk : (k : ℝ) < 6 / ε * r := by
      by_contra hc
      push Not at hc
      have : 6 * r ≤ k * ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hεpos] at hc; linarith
      linarith
    refine ⟨hk, ?_⟩
    have hkq : (k : ℝ) / q + k / qs ≤ k := by
      have : (k : ℝ) / q + 2 * (k / qs) ≤ k := by
        have := mul_le_mul_of_nonneg_left hrate.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        rw [mul_add, mul_one_div, mul_div_assoc', mul_comm (k : ℝ) 2] at this
        have h' : (k : ℝ) * 1 = k := mul_one _
        rw [div_eq_mul_one_div (2 * (k : ℝ))] at this
        nlinarith [div_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hqsR.le]
      nlinarith [div_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hqsR.le]
    have hkb : (k : ℝ) ≤ 6 / ε * r := hk.le
    show |(y : ℝ) - x0| ≤ (3 + 6 / ε) * r
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨fun t ht y => ?_, fun t ht y hy => ?_⟩
  · have htt0 : t0 ≤ t := by
      have : (0 : ℝ) ≤ b * r := by positivity
      exact_mod_cast (show (t0 : ℝ) ≤ t by linarith)
    obtain ⟨k, rfl⟩ : ∃ k, t = t0 + k := ⟨t - t0, by omega⟩
    by_contra hy
    simp only [Bool.not_eq_false] at hy
    have := (key k y hy).1
    push_cast at ht
    have : (6 / ε) * r ≤ b * r := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); show 6 / ε ≤ 3 + 6 / ε; linarith
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, t = t0 + k := ⟨t - t0, by omega⟩
    exact (key k y hy).2

end S43

open S43 in
theorem solution (q qs : ℕ) (hq : 2 ≤ q) (hqs : 2 * q < qs)
    (hrate : 1 / (q : ℝ) + 2 / qs < 1) :
    ∃ c a b : ℝ, 0 < c ∧ 1 ≤ a ∧ 1 ≤ b ∧ ∀ L : ℕ,
      (∀ (r : ℝ), 1 ≤ r → 2 * r ≤ c * L → ∀ (x : ℤ) (E : Finset ℤ),
        (∀ y ∈ E, IsQubitSite L y ∧ (|y - x| : ℝ) ≤ r) →
        (∃ t : ℕ, (t : ℝ) ≤ a * r ∧
          ∀ y, (repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).openS L y = 0) ∧
        ∀ t : ℕ, ∀ y : ℤ,
          ((repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).e y ≠ 0 →
            (|y - x| : ℝ) ≤ a * r) ∧
          ((repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).openS L y ≠ 0 →
            (|y - x| : ℝ) ≤ a * r)) ∧
      (∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → 2 * r ≤ c * L → ∀ (x0 : ℤ) (st : RepState),
        st.OpenValid L →
        (∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).openS L y = 0) →
        (∀ y, st.m y = true → (|y - x0| : ℝ) ≤ r) →
        (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).m y = false) ∧
        ∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).m y = true →
          (|y - x0| : ℝ) ≤ b * r) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqsR : (0 : ℝ) ≤ qs := Nat.cast_nonneg _
  have hε : 0 < 1 - 1 / (q : ℝ) - 2 / qs := by linarith
  refine ⟨1 / (12 * ((q : ℝ) + 6)), 12 * q * qs + 30 * q + 33 * qs + 34,
    3 + 6 / (1 - 1 / (q : ℝ) - 2 / qs), by positivity, by nlinarith, ?_, ?_⟩
  · have : 0 ≤ 6 / (1 - 1 / (q : ℝ) - 2 / qs) := by positivity
    linarith
  · intro L
    refine ⟨fun r hr hrL x E hE => part1 q qs hq hqs L r hr hrL x E hE,
      fun t0 r hr _ x0 st _ hs hm => part2 q qs hq hqs hrate L t0 r hr x0 st hs hm⟩
