-- Prove2me | solution 1 for LocalDecodersFT.lemma_3_9
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T02:13:36.660412+00:00
-- url     : https://prove2.me/submissions/850aaa0e-5cd7-4065-aed2-b2daafbd5344

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

open LocalDecodersFT

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace L39

def code0 : TICode 1 1 where
  P := {((fun _ => 0), 0)}
  d0 := 1
  d0_pos := Nat.one_pos
  local_check := by
    intro nj hnj
    simp only [Finset.mem_singleton] at hnj
    subst hnj
    simp [l1norm]
  nx := 0
  PX := fun a => Fin.elim0 a
  commute := fun a => Fin.elim0 a

def lft : Fin 1 → ℤ := fun _ => -1

def rule0 (f : (Fin 1 → ℤ) → Cell 1 0 1) : Cell 1 0 1 :=
  { e := fun j => (f 0).e j + (if (f 0).s = 1 ∧ (f lft).s = 0 then 1 else 0),
    s := (f 0).s * (f lft).s,
    m := 0,
    c := (f 0).c + 1 }

def A0 : CARule 1 1 0 1 where
  code := code0
  N := {0, lft}
  rule := rule0
  d1 := 1
  d1_pos := Nat.one_pos

lemma shift_zero' (y : Site 1 0) : shift y 0 = y := by
  funext i; simp [shift]

lemma traj_succ (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0) :
    A0.traj E (t + 1) y = rule0 (fun n => A0.traj E t (shift y n)) := rfl

lemma traj_s_succ (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0) :
    (A0.traj E (t + 1) y).s = (A0.traj E t y).s * (A0.traj E t (shift y lft)).s := by
  rw [traj_succ]; simp only [rule0, shift_zero']

lemma traj_e_succ (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0) (j : Fin 1) :
    (A0.traj E (t + 1) y).e j = (A0.traj E t y).e j +
      (if (A0.traj E t y).s = 1 ∧ (A0.traj E t (shift y lft)).s = 0 then 1 else 0) := by
  rw [traj_succ]; simp only [rule0, shift_zero']

lemma synd0 (u : Qb 1 0 1 → ZMod 2) (x : Site 1 0) : code0.synd u x = u (x, 0) := by
  simp only [TICode.synd, code0, Finset.sum_singleton]
  have : shift x (fun _ => (0 : ℤ)) = x := shift_zero' x
  rw [this]

lemma traj_s_zero (E : Qb 1 0 1 → ZMod 2) (y : Site 1 0) : (A0.traj E 0 y).s = E (y, 0) := by
  show code0.synd E y = E (y, 0)
  exact synd0 E y

lemma traj_e_zero (E : Qb 1 0 1 → ZMod 2) (y : Site 1 0) (j : Fin 1) : (A0.traj E 0 y).e j = 0 := rfl

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma fin1_eq (j : Fin 1) : j = 0 := Subsingleton.elim _ _

/-- syndrome consistency -/
lemma consist (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (x : Site 1 0) :
    (A0.traj E t x).s = E (x, 0) + (A0.traj E t x).e 0 := by
  induction t generalizing x with
  | zero => rw [traj_s_zero, traj_e_zero, add_zero]
  | succ t ih =>
    rw [traj_s_succ, traj_e_succ, ih x, ih (shift x lft)]
    rcases zmod2_cases (E (x, 0) + (A0.traj E t x).e 0) with h1 | h1 <;>
    rcases zmod2_cases (E (shift x lft, 0) + (A0.traj E t (shift x lft)).e 0) with h2 | h2
    · rw [← add_assoc, h1, h2]; simp
    · rw [← add_assoc, h1, h2]; simp
    · rw [← add_assoc, h1, h2]; simp; decide
    · rw [← add_assoc, h1, h2]; simp

lemma isCA : IsCADecoder A0 0 where
  zero_mem := by simp [A0]
  local_rule := by
    intro f g hfg
    have h0 : f 0 = g 0 := hfg 0 (by simp [A0])
    have h1 : f lft = g lft := hfg lft (by simp [A0])
    simp only [A0, rule0, h0, h1]
  clock := by intro f; rfl
  defect_gated := by
    intro E t x j hne
    refine ⟨x, ?_, ?_⟩
    · simp [tdist, A0]
    · rw [traj_e_succ] at hne
      by_contra hs
      have : ¬ ((A0.traj E t x).s = 1 ∧ (A0.traj E t (shift x lft)).s = 0) := fun h => hs h.1
      rw [if_neg this, add_zero] at hne
      exact hne rfl
  syndrome_consistent := by
    intro E t x
    rw [consist]
    show _ = code0.synd _ x
    rw [synd0]
    rfl
  corrections_via_syndromes := by
    intro f g hfg
    refine ⟨rfl, fun j => ?_⟩
    simp only [A0, rule0, add_sub_cancel_left, (hfg 0).1, (hfg lft).1]
  trivial_messages := by intro f _ _; rfl

/-! ## Positions on the line -/

def pos (y : Site 1 0) : ℤ := (y 0).valMinAbs

lemma pos_shift (y : Site 1 0) (n : Fin 1 → ℤ) : pos (shift y n) = pos y + n 0 := by
  simp only [pos, shift, ZMod.valMinAbs_def_zero]
  rfl

lemma site_ext (y y' : Site 1 0) (h : pos y = pos y') : y = y' := by
  funext i
  rw [fin1_eq i]
  simp only [pos, ZMod.valMinAbs_def_zero] at h
  exact h

lemma tdist_eq (x y : Site 1 0) : tdist x y = (pos x - pos y).natAbs := by
  simp only [tdist, pos, Fin.sum_univ_one, ZMod.valMinAbs_def_zero]
  rfl

lemma mem_ball (x y : Site 1 0) (r : ℝ) : y ∈ ball x r ↔ |((pos x - pos y : ℤ) : ℝ)| ≤ r := by
  simp only [ball, Set.mem_setOf_eq, tdist_eq, Nat.cast_natAbs, Int.cast_abs]

def back (y : Site 1 0) (k : ℕ) : Site 1 0 := shift y (fun _ => -(k : ℤ))

lemma pos_back (y : Site 1 0) (k : ℕ) : pos (back y k) = pos y - k := by
  rw [back, pos_shift]; ring

lemma back_zero (y : Site 1 0) : back y 0 = y := by
  apply site_ext; rw [pos_back]; simp

lemma back_lft (y : Site 1 0) (k : ℕ) : back (shift y lft) k = back y (k + 1) := by
  apply site_ext; rw [pos_back, pos_back, pos_shift]; simp [lft]; ring

/-- closed form of the syndrome channel -/
lemma s_closed (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0) :
    (A0.traj E t y).s = if ∀ k ≤ t, E (back y k, 0) = 1 then 1 else 0 := by
  induction t generalizing y with
  | zero =>
    rw [traj_s_zero]
    have : (∀ k ≤ 0, E (back y k, 0) = 1) ↔ E (y, 0) = 1 := by
      constructor
      · intro h; have := h 0 le_rfl; rwa [back_zero] at this
      · intro h k hk; rw [Nat.le_zero.mp hk, back_zero]; exact h
    rw [if_congr this rfl rfl]
    rcases zmod2_cases (E (y, 0)) with h | h
    · rw [h, if_neg (by decide)]
    · rw [h, if_pos rfl]
  | succ t ih =>
    rw [traj_s_succ, ih y, ih (shift y lft)]
    simp only [back_lft]
    by_cases hP : ∀ k ≤ t, E (back y k, 0) = 1
    · by_cases hQ : ∀ k ≤ t, E (back y (k + 1), 0) = 1
      · have hR : ∀ k ≤ t + 1, E (back y k, 0) = 1 := by
          intro k hk
          rcases k with _ | k
          · exact hP 0 (Nat.zero_le _)
          · exact hQ k (by omega)
        rw [if_pos hP, if_pos hQ, if_pos hR, mul_one]
      · have hR : ¬ ∀ k ≤ t + 1, E (back y k, 0) = 1 := by
          intro h; apply hQ; intro k hk; exact h (k + 1) (by omega)
        rw [if_pos hP, if_neg hQ, if_neg hR, mul_zero]
    · have hR : ¬ ∀ k ≤ t + 1, E (back y k, 0) = 1 := by
        intro h; apply hP; intro k hk; exact h k (by omega)
      rw [if_neg hP, if_neg hR, zero_mul]

lemma s_one (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0) (h : (A0.traj E t y).s ≠ 0) :
    ∀ k ≤ t, E (back y k, 0) = 1 := by
  rw [s_closed] at h
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

/-- corrections only where there are errors -/
lemma e_supp (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0) (j : Fin 1)
    (h : (A0.traj E t y).e j ≠ 0) : E (y, 0) ≠ 0 := by
  induction t with
  | zero => exact absurd (traj_e_zero E y j) h
  | succ t ih =>
    rw [traj_e_succ] at h
    by_cases hc : (A0.traj E t y).s = 1 ∧ (A0.traj E t (shift y lft)).s = 0
    · have := s_one E t y (by rw [hc.1]; decide) 0 (Nat.zero_le _)
      rw [back_zero] at this
      rw [this]; decide
    · rw [if_neg hc, add_zero] at h
      exact ih h

lemma noflip (E : Qb 1 0 1 → ZMod 2) (t : ℕ) (y : Site 1 0)
    (h : ¬ ((A0.traj E t y).s = 1)) : ∀ j, (A0.traj E (t + 1) y).e j = (A0.traj E t y).e j := by
  intro j
  rw [traj_e_succ]
  have : ¬ ((A0.traj E t y).s = 1 ∧ (A0.traj E t (shift y lft)).s = 0) := fun hc => h hc.1
  rw [if_neg this, add_zero]

lemma erosion : A0.IsLinearClusterErosion 0 := by
  refine ⟨3, by norm_num, ?_⟩
  intro r hr x E hE
  have hsupp : ∀ y, E (y, 0) ≠ 0 → |((pos x - pos y : ℤ) : ℝ)| ≤ r := by
    intro y hy
    have := hE (y, 0) hy
    rwa [mem_ball] at this
  -- a nonzero syndrome forces `t ≤ 2r`
  have hst : ∀ t y, (A0.traj E t y).s ≠ 0 → (t : ℝ) ≤ 2 * r ∧ |((pos x - pos y : ℤ) : ℝ)| ≤ r := by
    intro t y hs
    have h1 := s_one E t y hs
    have ha := hsupp y (by have := h1 0 (Nat.zero_le _); rw [back_zero] at this; rw [this]; decide)
    have hb := hsupp (back y t) (by rw [h1 t le_rfl]; decide)
    rw [pos_back] at hb
    refine ⟨?_, ha⟩
    have e1 := (abs_le.mp ha)
    have e2 := (abs_le.mp hb)
    push_cast at e1 e2
    linarith [e1.1, e1.2, e2.1, e2.2]
  refine ⟨?_, ?_, ?_⟩
  · intro t y hy
    rcases hy with hs | hm
    · obtain ⟨h1, h2⟩ := hst t y hs
      refine ⟨?_, by linarith⟩
      rw [mem_ball]; linarith
    · exact absurd (Subsingleton.elim _ _) hm
  · intro t qb hqb
    have := e_supp E t qb.1 qb.2 hqb
    have h := hsupp qb.1 this
    rw [mem_ball]; linarith
  · intro t t' ht htt'
    have key : ∀ k, t ≤ k → A0.corr E (k + 1) = A0.corr E k := by
      intro k hk
      funext qb
      show (A0.traj E (k + 1) qb.1).e qb.2 = (A0.traj E k qb.1).e qb.2
      apply noflip
      intro hs1
      have := (hst k qb.1 (by rw [hs1]; decide)).1
      have hk' : (t : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, key (t + d) (by omega), ih (by omega)]

def mk (z : ℤ) : Site 1 0 := shift (0 : Site 1 0) (fun _ => z)

lemma pos_zero : pos (0 : Site 1 0) = 0 := by
  simp only [pos, ZMod.valMinAbs_def_zero]; rfl

lemma pos_mk (z : ℤ) : pos (mk z) = z := by
  rw [mk, pos_shift, pos_zero, zero_add]

/-- a right-infinite tail of errors keeps the decoder busy forever -/
lemma tail_moves (E : Qb 1 0 1 → ZMod 2) (a : ℤ)
    (h1 : ∀ y, a ≤ pos y → E (y, 0) = 1) (h0 : ∀ y, pos y = a - 1 → E (y, 0) = 0) (t : ℕ) :
    A0.corr E (t + 1) ≠ A0.corr E t := by
  intro heq
  have hs1 : (A0.traj E t (mk (a + t))).s = 1 := by
    rw [s_closed, if_pos]
    intro k hk
    apply h1
    rw [pos_back, pos_mk]
    have : (k : ℤ) ≤ t := by exact_mod_cast hk
    linarith
  have hs0 : (A0.traj E t (shift (mk (a + t)) lft)).s = 0 := by
    rw [s_closed, if_neg]
    intro h
    have h' := h t le_rfl
    rw [back_lft, h0 _ (by rw [pos_back, pos_mk]; push_cast; ring)] at h'
    exact absurd h' (by decide)
  have h2 := congrFun heq (mk (a + t), 0)
  simp only [CARule.corr] at h2
  rw [traj_e_succ, if_pos ⟨hs1, hs0⟩] at h2
  have h3 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun z => z - (A0.traj E t (mk (a + t))).e 0) h2
    simpa using this
  exact absurd h3 (by decide)

lemma netCorr_tail (E : Qb 1 0 1 → ZMod 2) (a : ℤ)
    (h1 : ∀ y, a ≤ pos y → E (y, 0) = 1) (h0 : ∀ y, pos y = a - 1 → E (y, 0) = 0) :
    A0.netCorr 0 E = 0 := by
  unfold CARule.netCorr
  rw [dif_neg]
  rintro ⟨t0, ht0⟩
  exact tail_moves E a h1 h0 t0 (ht0 (t0 + 1) (by omega))

lemma single_net (E : Qb 1 0 1 → ZMod 2) (h1 : ∀ y, E (y, 0) = 1 ↔ pos y = 0) :
    A0.netCorr 0 E (mk 0, 0) = 1 := by
  have hstab : ∀ t, 1 ≤ t → A0.corr E (t + 1) = A0.corr E t := by
    intro t ht
    funext qb
    show (A0.traj E (t + 1) qb.1).e qb.2 = (A0.traj E t qb.1).e qb.2
    apply noflip
    intro hs
    have hh := s_one E t qb.1 (by rw [hs]; decide)
    have a0 := (h1 _).mp (hh 0 (Nat.zero_le _))
    have a1 := (h1 _).mp (hh 1 ht)
    rw [back_zero] at a0
    rw [pos_back] at a1
    push_cast at a1
    omega
  have hval : ∀ t, 1 ≤ t → A0.corr E t (mk 0, 0) = 1 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h
        show (A0.traj E 1 (mk 0)).e 0 = 1
        rw [traj_e_succ, traj_e_zero, if_pos]
        · simp
        · constructor
          · rw [traj_s_zero]; exact (h1 _).mpr (pos_mk 0)
          · rw [traj_s_zero]
            rcases zmod2_cases (E (shift (mk 0) lft, 0)) with h' | h'
            · exact h'
            · have := (h1 _).mp h'
              rw [pos_shift, pos_mk] at this
              simp [lft] at this
      · rw [hstab t h]; exact ih h
  have hex : ∃ t0, ∀ t, t0 ≤ t → A0.corr E t = A0.corr E t0 := by
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, hstab (1 + d) (by omega), ih (by omega)]
  unfold CARule.netCorr
  rw [dif_pos hex]
  have hc := hex.choose_spec
  rw [← hc (hex.choose + 1) (by omega)]
  exact hval _ (by omega)

end L39

open L39 in
theorem solution : ¬ (∀ {D ne nm q L : ℕ} (A : CARule D ne nm q) (hA : IsCADecoder A L)
    (hcl : A.IsLinearClusterErosion L), A.IsClusterDecoupling L) := by
  intro h
  obtain ⟨mu, hmu, hdec⟩ := h A0 isCA erosion
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈mu⌉₊ + 2 := ⟨_, rfl⟩
  have ha2 : (2 : ℤ) ≤ a := by rw [ha]; push_cast; linarith [Nat.cast_nonneg (α := ℤ) ⌈mu⌉₊]
  have hamu : mu < (a : ℝ) := by
    rw [ha]; push_cast
    have := Nat.le_ceil mu
    linarith
  let E : Qb 1 0 1 → ZMod 2 := fun qb => if pos qb.1 = 0 ∨ (a : ℤ) ≤ pos qb.1 then 1 else 0
  have hE1 : ∀ y, (a : ℤ) ≤ pos y → E (y, 0) = 1 := by
    intro y hy; simp only [E]; rw [if_pos (Or.inr hy)]
  have hE0 : ∀ y, pos y = (a : ℤ) - 1 → E (y, 0) = 0 := by
    intro y hy; simp only [E]; rw [if_neg]; omega
  have hfar : ∀ y, (a : ℤ) ≤ pos y → y ∉ ball (0 : Site 1 0) (mu * 1) := by
    intro y hy hb
    rw [mem_ball, pos_zero, zero_sub, Int.cast_neg, abs_neg, mul_one] at hb
    have h1 : ((a : ℤ) : ℝ) ≤ ((pos y : ℤ) : ℝ) := by exact_mod_cast hy
    have h2 : ((pos y : ℤ) : ℝ) ≤ |((pos y : ℤ) : ℝ)| := le_abs_self _
    push_cast at h1
    linarith
  have hann : ∀ qb, E qb ≠ 0 → qb.1 ∉ ball (0 : Site 1 0) (mu * 1) \ ball 0 1 := by
    intro qb hq hmem
    have hc : pos qb.1 = 0 ∨ (a : ℤ) ≤ pos qb.1 := by
      by_contra hc
      apply hq
      simp only [E]
      rw [if_neg hc]
    rcases hc with hc | hc
    · apply hmem.2
      rw [mem_ball, pos_zero, hc]; simp
    · exact hfar qb.1 hc hmem.1
  have key := congrFun (hdec 1 le_rfl 0 E hann) (mk 0, 0)
  rw [netCorr_tail E a hE1 hE0] at key
  rw [netCorr_tail (CARule.restrict E (ball 0 (mu * 1))ᶜ) a] at key
  · simp only [Pi.add_apply, Pi.zero_apply, add_zero] at key
    rw [single_net (CARule.restrict E (ball 0 1))] at key
    · exact absurd key (by decide)
    · intro y
      simp only [CARule.restrict]
      constructor
      · intro hy
        by_cases hb : y ∈ ball (0 : Site 1 0) 1
        · rw [if_pos hb] at hy
          rw [mem_ball, pos_zero, zero_sub, Int.cast_neg, abs_neg] at hb
          by_contra hne
          have hc : (a : ℤ) ≤ pos y := by
            by_contra hc
            simp only [E] at hy
            rw [if_neg (by tauto)] at hy
            exact absurd hy (by decide)
          have h1 : ((a : ℤ) : ℝ) ≤ ((pos y : ℤ) : ℝ) := by exact_mod_cast hc
          have h2 : ((pos y : ℤ) : ℝ) ≤ |((pos y : ℤ) : ℝ)| := le_abs_self _
          have h3 : ((2 : ℤ) : ℝ) ≤ ((a : ℤ) : ℝ) := by exact_mod_cast ha2
          push_cast at h1 h3
          linarith
        · rw [if_neg hb] at hy
          exact absurd hy (by decide)
      · intro hy
        have hb : y ∈ ball (0 : Site 1 0) 1 := by
          rw [mem_ball, pos_zero, hy]; simp
        rw [if_pos hb]
        simp only [E]
        rw [if_pos (Or.inl hy)]
  · intro y hy
    simp only [CARule.restrict]
    rw [if_pos (show y ∈ (ball (0 : Site 1 0) (mu * 1))ᶜ from hfar y hy)]
    exact hE1 y hy
  · intro y hy
    simp only [CARule.restrict]
    split_ifs
    · exact hE0 y hy
    · rfl
