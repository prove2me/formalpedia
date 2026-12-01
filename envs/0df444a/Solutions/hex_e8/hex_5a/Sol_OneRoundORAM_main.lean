-- Prove2me | solution 1 for OneRoundORAM.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:49:21.901663+00:00
-- url     : https://prove2.me/submissions/741f39d5-0921-4420-baac-647ef49be797

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM


namespace OneRoundORAM
open Classical

section Base
variable {k : ℕ} {B₁ B₂ St R : Type} {N₁ N₂ : ℕ}

theorem runFrom_append (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l₁ l₂ : List (Op N₁ B₁)) :
    O.runFrom ω c (l₁ ++ l₂) = O.runFrom ω c l₁ ++ O.runFrom ω (O.configAfter ω c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons op l ih => simp [Scheme.runFrom, Scheme.configAfter, ih]

theorem configAfter_append (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l₁ l₂ : List (Op N₁ B₁)) :
    O.configAfter ω c (l₁ ++ l₂) = O.configAfter ω (O.configAfter ω c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons op l ih => simp [Scheme.configAfter, ih]

theorem length_runFrom (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l : List (Op N₁ B₁)) : (O.runFrom ω c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons op l ih => simp [Scheme.runFrom, ih]

theorem runFrom_getD (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l₁ : List (Op N₁ B₁)) (op : Op N₁ B₁) (l₂ : List (Op N₁ B₁)) (d) :
    (O.runFrom ω c (l₁ ++ op :: l₂)).getD l₁.length d =
      (O.step ω (O.configAfter ω c l₁) op).1 := by
  rw [runFrom_append, List.getD_append_right _ _ _ _ (by rw [length_runFrom])]
  simp [length_runFrom, Scheme.runFrom]

theorem mem_runFrom_reads (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (l : List (Op N₁ B₁)) (P : List (Fin N₂) → Prop)
    (hP : ∀ M op st, P (O.reads M op st ω)) :
    ∀ e ∈ O.runFrom ω c l, P e.2.1 := by
  induction l generalizing c with
  | nil => simp [Scheme.runFrom]
  | cons op l ih =>
    intro e he
    simp only [Scheme.runFrom, List.mem_cons] at he
    rcases he with rfl | he
    · exact hP _ _ _
    · exact ih _ e he

/-- Ideal memory after a list of operations. -/
def idealAfter : (Fin N₁ → Option B₁) → List (Op N₁ B₁) → (Fin N₁ → Option B₁)
  | M, [] => M
  | M, op :: ops => idealAfter
      (match op with
        | .rd _ => M
        | .wr a d => Function.update M a (some d)) ops

theorem not_fails_append (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (M : Fin N₁ → Option B₁) (l₁ l₂ : List (Op N₁ B₁))
    (h : ¬ O.failsFrom ω c M (l₁ ++ l₂)) :
    ¬ O.failsFrom ω (O.configAfter ω c l₁) (idealAfter M l₁) l₂ := by
  induction l₁ generalizing c M with
  | nil => simpa [Scheme.configAfter, idealAfter] using h
  | cons op l ih =>
    apply ih
    intro h'
    apply h
    simp only [List.cons_append, Scheme.failsFrom]
    right
    cases op <;> exact h'

theorem not_fails_rd (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂)
    (M : Fin N₁ → Option B₁) (a : Fin N₁) (l : List (Op N₁ B₁))
    (h : ¬ O.failsFrom ω c M (.rd a :: l)) :
    (O.step ω c (.rd a)).1.1 = M a := by
  by_contra h'
  exact h (Or.inl h')

theorem idealAfter_writes (b : Fin N₁ → B₁) (M : Fin N₁ → Option B₁) (l : List (Fin N₁))
    (x : Fin N₁) :
    idealAfter M (l.map (fun i => Op.wr i (b i))) x = if x ∈ l then some (b x) else M x := by
  induction l generalizing M with
  | nil => simp [idealAfter]
  | cons i l ih =>
    simp only [List.map_cons, idealAfter, ih, List.mem_cons]
    by_cases hx : x ∈ l
    · simp [hx]
    · by_cases hxi : x = i
      · subst hxi; simp [hx]
      · simp [hx, hxi]

theorem idealAfter_rds (M : Fin N₁ → Option B₁) (l : List (Op N₁ B₁))
    (hl : ∀ op ∈ l, ∃ a, op = Op.rd a) : idealAfter M l = M := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    obtain ⟨a, rfl⟩ := hl op (by simp)
    simp only [idealAfter]
    exact ih (fun o ho => hl o (by simp [ho]))

theorem prob_eq_zero {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) (h : prob P = 0) :
    ∀ ω, ¬ P ω := by
  intro ω hω
  unfold prob at h
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · have : (Finset.univ.filter P).card = 0 := by exact_mod_cast h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ ω) hω
  · exact hc h

theorem prob_eq_card {Ω : Type} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop)
    (h : prob P = prob Q) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  unfold prob at h
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_left_inj' hc] at h
  exact_mod_cast h

end Base

section Balls
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}

theorem ballCount_pos_iff (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁) :
    0 < ballCount c β ↔
      (∃ q, c.mem q = some (Sum.inl β)) ∨ ∃ j, c.st.2 j = some β := by
  unfold ballCount
  rw [Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.card_pos]
  simp [Finset.Nonempty]

theorem two_le_ballCount_of (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (q x : Fin N₂) (hq : c.mem q = some (Sum.inl β)) (hx : c.mem x = some (Sum.inl β))
    (hne : q ≠ x) : 2 ≤ ballCount c β := by
  unfold ballCount
  have : 2 ≤ (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))).card := by
    have hsub : ({q, x} : Finset (Fin N₂)) ⊆ Finset.univ.filter (fun i => c.mem i = some (Sum.inl β)) := by
      intro y hy; simp at hy; rcases hy with rfl | rfl <;> simp [hq, hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this; exact this
  omega

theorem two_le_ballCount_of' (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (q : Fin N₂) (j : Fin r) (hq : c.mem q = some (Sum.inl β)) (hj : c.st.2 j = some β) :
    2 ≤ ballCount c β := by
  unfold ballCount
  have h1 : 0 < (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))).card :=
    Finset.card_pos.2 ⟨q, by simp [hq]⟩
  have h2 : 0 < (Finset.univ.filter (fun j => c.st.2 j = some β)).card :=
    Finset.card_pos.2 ⟨j, by simp [hj]⟩
  omega

theorem ballCount_init (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (β : B₁) : ballCount O.initConfig β = 0 := by
  unfold ballCount
  simp [Scheme.initConfig, hbb.1]

theorem ballCount_configAfter_le (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (β : B₁) (c) (l : List (Op N₁ B₁)) :
    ballCount (O.configAfter ω c l) β ≤ ballCount c β + l.countP (fun op => op.ball = some β) := by
  induction l generalizing c with
  | nil => simp [Scheme.configAfter]
  | cons op l ih =>
    simp only [Scheme.configAfter, List.countP_cons]
    have h1 := ih (O.step ω c op).2
    have h2 := (hbb.2 ω c op).1 β
    by_cases hh : op.ball = some β
    · simp only [hh, if_true, decide_true] at h2 ⊢; omega
    · simp only [hh, if_false, decide_false] at h2 ⊢; omega

end Balls

end OneRoundORAM


namespace OneRoundORAM
open Classical

section Static
variable {k : ℕ} {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}
variable (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)

theorem step_rd_mem (hst : O.IsStatic) (ω : R) (c) (a : Fin N₁) :
    (O.step ω c (.rd a)).2.mem = c.mem := by
  simp only [Scheme.step]; exact hst c.mem a c.st ω

theorem configAfter_rds (hbb : O.IsBallsInBins) (hst : O.IsStatic) (ω : R) (c)
    (L : List (Op N₁ B₁)) (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) :
    (O.configAfter ω c L).mem = c.mem ∧
      ∀ β, ballCount (O.configAfter ω c L) β ≤ ballCount c β := by
  induction L generalizing c with
  | nil => simp [Scheme.configAfter]
  | cons op l ih =>
    obtain ⟨a, rfl⟩ := hL op (by simp)
    obtain ⟨h1, h2⟩ := ih (O.step ω c (.rd a)).2 (fun o ho => hL o (by simp [ho]))
    refine ⟨?_, fun β => ?_⟩
    · simp only [Scheme.configAfter]; rw [h1, step_rd_mem O hst]
    · simp only [Scheme.configAfter]
      refine (h2 β).trans ?_
      have := (hbb.2 ω c (.rd a)).1 β
      simpa [Op.ball] using this

theorem hit (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (q : Fin N₂) (hq : c.mem q = some (Sum.inl β))
    (h1 : ballCount c β ≤ 1) (hout : (O.step ω c (.rd a)).1.1 = some β) :
    q ∈ O.reads c.mem (.rd a) c.st ω := by
  rcases (hbb.2 ω c (.rd a)).2 β hout with h | ⟨j, hj⟩
  · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    by_contra hqx
    have hne : q ≠ x := fun e => hqx (e ▸ hx)
    have := two_le_ballCount_of c β q x hq hxe hne; omega
  · have := two_le_ballCount_of' c β q j hq hj; omega

theorem present (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (hout : (O.step ω c (.rd a)).1.1 = some β) :
    0 < ballCount c β := by
  rw [ballCount_pos_iff]
  rcases (hbb.2 ω c (.rd a)).2 β hout with h | h
  · obtain ⟨x, -, hxe⟩ := List.mem_map.1 h; exact Or.inl ⟨x, hxe⟩
  · exact Or.inr h

end Static

theorem countP_le_one {α : Type} (p : α → Bool) (l : List α) (hl : l.Nodup)
    (hp : ∀ x ∈ l, ∀ y ∈ l, p x → p y → x = y) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    by_cases hx : p x
    · have : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        have := hp x (by simp) y (by simp [hy]) hx hpy
        exact hl.1 (this ▸ hy)
      simp [this, hx]
    · have := ih hl.2 (fun a ha b hb => hp a (by simp [ha]) b (by simp [hb]))
      simp [hx, this]

theorem trans_getD {k : ℕ} {B₁ B₂ St R : Type} {N₁ N₂ : ℕ} (O : Scheme k B₁ B₂ St R N₁ N₂)
    (ω : R) (l₁ : List (Op N₁ B₁)) (op : Op N₁ B₁) (l₂ : List (Op N₁ B₁)) (n : ℕ)
    (hn : l₁.length = n) :
    ((O.transcript ω (l₁ ++ op :: l₂)).getD n ([], [])).1 =
      O.reads (O.configAfter ω O.initConfig l₁).mem op (O.configAfter ω O.initConfig l₁).st ω := by
  subst hn
  unfold Scheme.transcript
  have : (([] : List (Fin N₂)), ([] : List (Fin N₂))) =
      (fun e : Option B₁ × List (Fin N₂) × List (Fin N₂) => e.2) (none, [], []) := rfl
  rw [this, List.getD_map, runFrom_getD]
  rfl

theorem idealAfter_append {N₁ : ℕ} {B₁ : Type} (M : Fin N₁ → Option B₁) (l₁ l₂ : List (Op N₁ B₁)) :
    idealAfter M (l₁ ++ l₂) = idealAfter (idealAfter M l₁) l₂ := by
  induction l₁ generalizing M with
  | nil => rfl
  | cons op l ih => simp only [List.cons_append, idealAfter]; exact ih _

theorem arith (N p r T s : ℕ) (h : T * N ≤ p * N + T * r + p * s) (hs : s * 2 + T = T * T)
    (hTN : T * T ≤ N) (hT : 1 ≤ T) : T ≤ 2 * p + r := by
  by_contra hc
  have hc : 2 * p + r < T := Nat.lt_of_not_le hc
  have hN : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hTN
  zify at *
  have hX : (0:ℤ) < 2*T*T - 3*p*T - 2*r + p := by nlinarith
  have hY : (0:ℤ) ≤ ((N:ℤ) - T*T) * (2*r + p*(T-1)) := by
    apply mul_nonneg <;> nlinarith
  have hZ : (0:ℤ) < N * (2*T*T - 3*p*T - 2*r + p) := by positivity
  nlinarith

end OneRoundORAM


namespace OneRoundORAM
open Classical

section OneRound
variable {B₁ B₂ St R : Type} {N₁ N₂ : ℕ}

theorem reads_one (O : Scheme 1 B₁ B₂ St R N₁ N₂) (M : Fin N₂ → Option B₂) (op : Op N₁ B₁)
    (st : St) (ω : R) : O.reads M op st ω = O.access 0 [] op st ω := by
  simp [Scheme.reads, List.finRange_succ]

theorem applyWrites_congr (M M' : Fin N₂ → Option B₂) (w : List (Fin N₂ × B₂)) (y : Fin N₂)
    (h : M y = M' y) : applyWrites M w y = applyWrites M' w y := by
  induction w generalizing M M' with
  | nil => simpa [applyWrites] using h
  | cons x w ih =>
    unfold applyWrites at *
    simp only [List.foldl_cons]
    apply ih
    by_cases hy : y = x.1
    · subst hy; simp
    · simp [Function.update_of_ne hy, h]

theorem configAfter_take_succ {k : ℕ} (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R)
    (c : Config St B₂ N₂) (L : List (Op N₁ B₁)) (n : ℕ) (hn : n < L.length) :
    O.configAfter ω c (L.take (n + 1)) = (O.step ω (O.configAfter ω c (L.take n)) L[n]).2 := by
  rw [List.take_succ_eq_append_getElem hn, configAfter_append]; rfl

end OneRound

section Stay
variable {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}

/-- `β` can only be at cell `x`: nowhere else in memory, and in no register. -/
def OnlyAt (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁) (x : Fin N₂) : Prop :=
  (∀ y, y ≠ x → c.mem y ≠ some (Sum.inl β)) ∧ (∀ j, c.st.2 j ≠ some β)

theorem onlyAt_of_le_one (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁) (x : Fin N₂)
    (hx : c.mem x = some (Sum.inl β)) (h1 : ballCount c β ≤ 1) : OnlyAt c β x := by
  refine ⟨fun y hy hyb => ?_, fun j hj => ?_⟩
  · have := two_le_ballCount_of c β x y hx hyb (Ne.symm hy); omega
  · have := two_le_ballCount_of' c β x j hx hj; omega

theorem ballCount_zero_of_onlyAt (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (x : Fin N₂) (h : OnlyAt c β x) (hx : c.mem x ≠ some (Sum.inl β)) : ballCount c β = 0 := by
  by_contra h0
  have hpos : 0 < ballCount c β := Nat.pos_of_ne_zero h0
  rw [ballCount_pos_iff] at hpos
  rcases hpos with ⟨q, hq⟩ | ⟨j, hj⟩
  · by_cases hqx : q = x
    · subst hqx; exact hx hq
    · exact h.1 q hqx hq
  · exact h.2 j hj

theorem onlyAt_of_ballCount_zero (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (β : B₁)
    (x : Fin N₂) (h : ballCount c β = 0) : OnlyAt c β x := by
  have : ¬ (0 < ballCount c β) := by omega
  rw [ballCount_pos_iff] at this
  push Not at this
  exact ⟨fun y _ => this.1 y, this.2⟩

/-- No teleportation: a ball sitting in an unread cell either stays there or vanishes. -/
theorem onlyAt_step (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (op : Op N₁ B₁) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hxr : x ∉ O.reads c.mem op c.st ω) (hop : op.ball ≠ some β) :
    OnlyAt (O.step ω c op).2 β x := by
  by_cases hx : c.mem x = some (Sum.inl β)
  · -- counterfactual configuration with cell `x` emptied
    set c₀ : Config (BState m r B₁) (BBlock B₁ w₂) N₂ := ⟨c.st, Function.update c.mem x none⟩
    have h0 : ballCount c₀ β = 0 := by
      apply ballCount_zero_of_onlyAt c₀ β x
      · refine ⟨fun y hy => ?_, h.2⟩
        simp only [c₀, Function.update_of_ne hy]; exact h.1 y hy
      · simp [c₀]
    have hreads : O.reads c₀.mem op c₀.st ω = O.reads c.mem op c.st ω := by
      rw [reads_one, reads_one]
    have hdr : (O.reads c.mem op c.st ω).map c₀.mem = (O.reads c.mem op c.st ω).map c.mem := by
      apply List.map_congr_left
      intro y hy
      have hyx : y ≠ x := fun e => hxr (e ▸ hy)
      simp [c₀, Function.update_of_ne hyx]
    have hstep := (hbb.2 ω c₀ op).1 β
    rw [h0] at hstep
    simp only [hop, if_false, add_zero, Nat.le_zero] at hstep
    have hz := onlyAt_of_ballCount_zero _ β x hstep
    have e1 : (O.step ω c₀ op).2.st = (O.step ω c op).2.st := by
      simp only [Scheme.step]; rw [hreads, hdr]
    have e2 : ∀ y, y ≠ x → (O.step ω c₀ op).2.mem y = (O.step ω c op).2.mem y := by
      intro y hy
      simp only [Scheme.step]; rw [hreads, hdr]
      apply applyWrites_congr
      simp [c₀, Function.update_of_ne hy]
    refine ⟨fun y hy => ?_, fun j => ?_⟩
    · rw [← e2 y hy]; exact hz.1 y hy
    · rw [← e1]; exact hz.2 j
  · have h0 := ballCount_zero_of_onlyAt c β x h hx
    have hstep := (hbb.2 ω c op).1 β
    rw [h0] at hstep
    simp only [hop, if_false, add_zero, Nat.le_zero] at hstep
    exact onlyAt_of_ballCount_zero _ β x hstep

/-- Iterated no-teleportation along a prefix of a list of operations. -/
theorem onlyAt_run (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (L : List (Op N₁ B₁)) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hball : ∀ op ∈ L, op.ball ≠ some β) :
    ∀ n (hn : n ≤ L.length),
      (∀ i (hi : i < n), x ∉ O.reads (O.configAfter ω c (L.take i)).mem (L[i]'(by omega))
          (O.configAfter ω c (L.take i)).st ω) →
      OnlyAt (O.configAfter ω c (L.take n)) β x := by
  intro n
  induction n with
  | zero => intro _ _; simpa [Scheme.configAfter] using h
  | succ n ih =>
    intro hn hx
    rw [configAfter_take_succ O ω c L n (by omega)]
    apply onlyAt_step O hbb ω _ _ β x
    · exact ih (by omega) (fun i hi => hx i (by omega))
    · exact hx n (by omega)
    · exact hball _ (List.getElem_mem _)

/-- If the ball can only be at `x` and a read returns it, then `x` is read. -/
theorem read_of_onlyAt (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (a : Fin N₁) (β : B₁) (x : Fin N₂) (h : OnlyAt c β x)
    (hout : (O.step ω c (.rd a)).1.1 = some β) :
    c.mem x = some (Sum.inl β) ∧ x ∈ O.reads c.mem (.rd a) c.st ω := by
  have hpos := present O hbb ω c a β hout
  have hx : c.mem x = some (Sum.inl β) := by
    by_contra hx
    have := ballCount_zero_of_onlyAt c β x h hx; omega
  refine ⟨hx, hit O hbb ω c a β x hx ?_ hout⟩
  unfold ballCount
  have h1 : (Finset.univ.filter (fun i => c.mem i = some (Sum.inl β))) ⊆ {x} := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_contra hyx
    exact h.1 y (by simpa using hyx) hy
  have h2 : (Finset.univ.filter (fun j => c.st.2 j = some β)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j _; exact h.2 j
  have := Finset.card_le_card h1
  rw [h2]; simp only [Finset.card_singleton, Finset.card_empty] at this ⊢; omega

end Stay

end OneRoundORAM


namespace OneRoundORAM

section Counting

/-- Re-randomizing one coordinate: `(J, x) ↦ (update J t x, J t)` is a bijection. -/
theorem sum_update_coord {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (t : ι) (g : (ι → α) → ℕ) :
    ∑ J : ι → α, ∑ x : α, g (Function.update J t x) = Fintype.card α * ∑ J, g J := by
  let e : (ι → α) × α ≃ (ι → α) × α :=
    { toFun := fun p => (Function.update p.1 t p.2, p.1 t)
      invFun := fun p => (Function.update p.1 t p.2, p.1 t)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv e (fun p => g (Function.update p.1 t p.2)) (fun q => g q.1)
    (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum, mul_comm]

/-- Averaging over one coordinate for a function insensitive to that coordinate. -/
theorem sum_coord {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (t : ι) (f : (ι → α) → α → ℕ) (hf : ∀ J y x, f (Function.update J t y) x = f J x) :
    Fintype.card α * ∑ J : ι → α, f J (J t) = ∑ J : ι → α, ∑ x, f J x := by
  rw [← sum_update_coord t (fun J => f J (J t))]
  apply Finset.sum_congr rfl; intro J _
  apply Finset.sum_congr rfl; intro x _
  simp [hf]

/-- Exponential moment of the number of hits of a fixed set. -/
theorem sum_two_pow_hits {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (S : Finset α) :
    ∑ J : ι → α, 2 ^ (Finset.univ.filter (fun t => J t ∈ S)).card =
      (Fintype.card α + S.card) ^ Fintype.card ι := by
  have h1 : ∀ J : ι → α, 2 ^ (Finset.univ.filter (fun t => J t ∈ S)).card =
      ∏ t, (if J t ∈ S then 2 else 1) := by
    intro J
    rw [Finset.prod_ite]; simp
  simp_rw [h1]
  rw [(Fintype.prod_sum (fun (_ : ι) (x : α) => if x ∈ S then 2 else 1)).symm]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  have h2 : ∀ x : α, (if x ∈ S then 2 else 1) = 1 + (if x ∈ S then 1 else 0) := by
    intro x; split_ifs <;> rfl
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_boole]
  simp

/-- Markov's inequality in counting form. -/
theorem card_le_pow_markov {Ω : Type} [Fintype Ω] (f : Ω → ℕ) (u : ℕ) :
    (Finset.univ.filter (fun ω => u ≤ f ω)).card * 2 ^ u ≤ ∑ ω, 2 ^ f ω := by
  calc (Finset.univ.filter (fun ω => u ≤ f ω)).card * 2 ^ u
      = ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ f ω), 2 ^ u := by simp
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => u ≤ f ω), 2 ^ f ω := by
        apply Finset.sum_le_sum; intro ω hω
        simp only [Finset.mem_filter] at hω
        exact Nat.pow_le_pow_right (by norm_num) hω.2
    _ ≤ ∑ ω, 2 ^ f ω := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Counting items that are each witnessed by a distinct element of `U`. -/
theorem card_witness_le {α Y : Type} [Fintype α] (U : Finset Y) (P : Y → α → Prop)
    [DecidablePred (fun i => ∃ y ∈ U, P y i)]
    (hP : ∀ y i i', P y i → P y i' → i = i') :
    (Finset.univ.filter (fun i => ∃ y ∈ U, P y i)).card ≤ U.card := by
  classical
  have hsub : Finset.univ.filter (fun i => ∃ y ∈ U, P y i) ⊆
      U.biUnion (fun y => Finset.univ.filter (fun i => P y i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨y, hy, hPy⟩ := hi
    exact Finset.mem_biUnion.2 ⟨y, hy, by simp [hPy]⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ y ∈ U, (Finset.univ.filter (fun i => P y i)).card ≤ ∑ y ∈ U, 1 := by
        apply Finset.sum_le_sum; intro y _
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact hP y a b ha.2 hb.2
    _ = U.card := by simp

end Counting

end OneRoundORAM


namespace OneRoundORAM
open Classical

theorem list_split_at {α : Type} (L : List α) (n : ℕ) (hn : n < L.length) :
    L = L.take n ++ L[n] :: L.drop (n + 1) := by
  conv_lhs => rw [← List.take_append_drop n L]
  rw [List.getElem_cons_drop]

theorem list_split_app {α : Type} (L : List α) (n : ℕ) (hn : n < L.length) (L' : List α) :
    L ++ L' = L.take n ++ L[n] :: (L.drop (n + 1) ++ L') := by
  calc L ++ L' = (L.take n ++ L.drop n) ++ L' := by rw [List.take_append_drop]
    _ = _ := by rw [← List.getElem_cons_drop (h := hn), List.append_assoc, List.cons_append]

section Attack
variable {B₁ R : Type} {N₁ N₂ m r w₂ : ℕ}
variable (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) (b : Fin N₁ → B₁) {T : ℕ}

/-- First stage: write ball `b i` to address `i`, for all `i`. -/
def Wops : List (Op N₁ B₁) := (List.finRange N₁).map (fun i => Op.wr i (b i))

/-- Second stage: read the addresses `J 0, …, J (T-1)`. -/
def JL (J : Fin T → Fin N₁) : List (Op N₁ B₁) := List.ofFn (fun k => Op.rd (J k))

/-- Configuration after the first stage. -/
def cfgW (ω : R) : Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
  O.configAfter ω O.initConfig (Wops b)

/-- Configuration after the first stage and `n` reads of the second stage. -/
def cfg (ω : R) (J : Fin T → Fin N₁) (n : ℕ) : Config (BState m r B₁) (BBlock B₁ w₂) N₂ :=
  O.configAfter ω (cfgW O b ω) ((JL (B₁ := B₁) J).take n)

/-- Physical reads of the `k`-th read of the second stage. -/
def rds (ω : R) (J : Fin T → Fin N₁) (k : Fin T) : List (Fin N₂) :=
  O.access 0 [] (.rd (J k)) (cfg O b ω J k).st ω

/-- State at the end of the second stage. -/
def stT (ω : R) (J : Fin T → Fin N₁) : BState m r B₁ := (cfg O b ω J T).st

/-- Addresses whose ball sits in a cell after the first stage that a read of that address
from state `st` would not touch. -/
noncomputable def Sset (ω : R) (st : BState m r B₁) : Finset (Fin N₁) :=
  Finset.univ.filter (fun j => ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b j)) ∧
    x ∉ O.access 0 [] (.rd j) st ω)

/-- Reads of the `n`-th operation after the first stage, extracted from a transcript. -/
def Rk (N₁ : ℕ) {N₂ : ℕ} (tr : List (List (Fin N₂) × List (Fin N₂))) (n : ℕ) : List (Fin N₂) :=
  (tr.getD (N₁ + n) ([], [])).1

/-- The adversary's guess: `1` unless the final read hits a cell first touched by read `t`. -/
def guessT (N₁ T t : ℕ) {N₂ : ℕ} (tr : List (List (Fin N₂) × List (Fin N₂))) : Prop :=
  ¬ ∃ a ∈ Rk N₁ tr T, a ∈ Rk N₁ tr t ∧ ∀ k < t, a ∉ Rk N₁ tr k

theorem length_Wops : (Wops (N₁ := N₁) b).length = N₁ := by simp [Wops]

theorem length_JL (J : Fin T → Fin N₁) : (JL (B₁ := B₁) J).length = T := by simp [JL]

theorem JL_getElem (J : Fin T → Fin N₁) (i : ℕ) (hi : i < (JL (B₁ := B₁) J).length) :
    (JL (B₁ := B₁) J)[i] = Op.rd (J ⟨i, by simpa [length_JL] using hi⟩) := by
  simp [JL]

theorem JL_rd (J : Fin T → Fin N₁) : ∀ op ∈ JL (B₁ := B₁) J, ∃ a, op = Op.rd a := by
  intro op hop
  simp only [JL, List.mem_ofFn] at hop
  obtain ⟨k, rfl⟩ := hop
  exact ⟨J k, rfl⟩

theorem cfg_eq (ω : R) (J : Fin T → Fin N₁) (n : ℕ) :
    cfg O b ω J n = O.configAfter ω O.initConfig (Wops b ++ (JL (B₁ := B₁) J).take n) := by
  rw [configAfter_append]; rfl

theorem Rk_lt (ω : R) (J : Fin T → Fin N₁) (op : Op N₁ B₁) (k : Fin T) :
    Rk N₁ (O.transcript ω (Wops b ++ JL J ++ [op])) k = rds O b ω J k := by
  have hk : (k : ℕ) < (JL (B₁ := B₁) J).length := by simp [length_JL]
  have hsplit : Wops b ++ JL J ++ [op] =
      (Wops b ++ (JL J).take k) ++ (JL J)[(k : ℕ)] :: ((JL J).drop (k + 1) ++ [op]) := by
    rw [List.append_assoc, List.append_assoc, list_split_app _ k hk]
  unfold Rk
  rw [hsplit, trans_getD O ω _ _ _ _ (by simp [length_Wops]; omega)]
  rw [reads_one, JL_getElem, ← cfg_eq]
  rfl

theorem Rk_T (ω : R) (J : Fin T → Fin N₁) (op : Op N₁ B₁) :
    Rk N₁ (O.transcript ω (Wops b ++ JL J ++ [op])) T = O.access 0 [] op (stT O b ω J) ω := by
  unfold Rk
  rw [trans_getD O ω (Wops b ++ JL J) op [] _ (by simp [length_Wops, length_JL])]
  rw [reads_one, stT, cfg_eq, List.take_of_length_le (by simp [length_JL])]

theorem Rk_length (p : ℕ) (hp : O.WorstCaseOverhead p) (ω : R) (L : List (Op N₁ B₁)) (n : ℕ) :
    (Rk N₁ (O.transcript ω L) n).length ≤ p := by
  unfold Rk Scheme.transcript
  rw [List.getD_eq_getElem?_getD]
  cases h : ((O.runFrom ω O.initConfig L).map (·.2))[N₁ + n]? with
  | none => simp
  | some e =>
    simp only [Option.getD_some]
    have he : e ∈ (O.runFrom ω O.initConfig L).map (·.2) := List.mem_of_getElem? h
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact mem_runFrom_reads O ω _ L (fun l => l.length ≤ p) (fun M op st => hp.1 M op st ω) e' he'

variable {b}

theorem ballCount_cfgW_le (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (i : Fin N₁) : ballCount (cfgW O b ω) (b i) ≤ 1 := by
  have h := ballCount_configAfter_le O hbb ω (b i) O.initConfig (Wops b)
  rw [ballCount_init O hbb] at h
  refine h.trans ?_
  simp only [zero_add]
  apply countP_le_one
  · unfold Wops
    apply List.Nodup.map _ (List.nodup_finRange N₁)
    intro x y hxy; simp only [Op.wr.injEq] at hxy; exact hxy.1
  · intro x hx y hy hpx hpy
    simp only [Wops, List.mem_map] at hx hy
    obtain ⟨i₁, -, rfl⟩ := hx
    obtain ⟨i₂, -, rfl⟩ := hy
    simp only [Op.ball, decide_eq_true_eq, Option.some.injEq] at hpx hpy
    rw [hb (hpx.trans hpy.symm)]

theorem ideal_W (L : List (Op N₁ B₁)) (hL : ∀ op ∈ L, ∃ a, op = Op.rd a) (a : Fin N₁) :
    idealAfter (fun _ => none) (Wops b ++ L) a = some (b a) := by
  rw [idealAfter_append, idealAfter_rds _ L hL, Wops, idealAfter_writes]
  simp

theorem out_of_not_fails (ω : R) (L₁ L₂ : List (Op N₁ B₁)) (hL : ∀ op ∈ L₁, ∃ a, op = Op.rd a)
    (a : Fin N₁) (h : ¬ O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ L₁ ++ Op.rd a :: L₂)) :
    (O.step ω (O.configAfter ω O.initConfig (Wops b ++ L₁)) (.rd a)).1.1 = some (b a) := by
  have h2 := not_fails_append O ω _ _ _ _ h
  rw [not_fails_rd O ω _ _ a _ h2]
  exact ideal_W L₁ hL a

theorem ballCount_cfg_le (hbb : O.IsBallsInBins) (ω : R) (J : Fin T → Fin N₁) (n : ℕ) (β : B₁) :
    ballCount (cfg O b ω J n) β ≤ ballCount (cfgW O b ω) β := by
  have h := ballCount_configAfter_le O hbb ω β (cfgW O b ω) ((JL (B₁ := B₁) J).take n)
  have h0 : ((JL (B₁ := B₁) J).take n).countP (fun op => op.ball = some β) = 0 := by
    rw [List.countP_eq_zero]
    intro op hop
    obtain ⟨a, rfl⟩ := JL_rd J op (List.mem_of_mem_take hop)
    simp [Op.ball]
  rw [h0] at h; exact h

/-- If the ball of address `j` sits at `x` after the first stage and `x` is not read during
the first `n` reads, then the ball can only be at `x` after them. -/
theorem onlyAt_cfg (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (J : Fin T → Fin N₁) (j : Fin N₁) (x : Fin N₂)
    (hx : (cfgW O b ω).mem x = some (Sum.inl (b j))) (n : ℕ) (hn : n ≤ T)
    (hr : ∀ k : Fin T, (k : ℕ) < n → x ∉ rds O b ω J k) :
    OnlyAt (cfg O b ω J n) (b j) x := by
  have h0 := onlyAt_of_le_one _ _ _ hx (ballCount_cfgW_le O hbb hb ω j)
  have := onlyAt_run O hbb ω (cfgW O b ω) (JL (B₁ := B₁) J) (b j) x h0
    (fun op hop => by obtain ⟨a, rfl⟩ := JL_rd J op hop; simp [Op.ball])
    n (by simp [length_JL]; omega)
    (fun i hi => by
      have hiT : i < T := by omega
      have := hr ⟨i, hiT⟩ hi
      rw [reads_one, JL_getElem]
      exact this)
  exact this

/-- Left world: if the adversary outputs `1`, one of four bad events happened. -/
theorem left_bad (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (J : Fin T → Fin N₁) (t : Fin T)
    (hg : guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd (J t)]))) :
    O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd (J t)]) ∨
    (∃ j, (cfgW O b ω).st.2 j = some (b (J t))) ∨
    (∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
        ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k) ∨
    J t ∈ Sset O b ω (stT O b ω J) := by
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  have ht : (t : ℕ) < (JL (B₁ := B₁) J).length := by simp [length_JL]
  -- the `t`-th read returns the right ball
  have hsplit : Wops b ++ JL J ++ [Op.rd (J t)] =
      Wops b ++ (JL J).take t ++ Op.rd (J t) :: ((JL J).drop (t + 1) ++ [Op.rd (J t)]) := by
    rw [List.append_assoc, List.append_assoc, list_split_app _ t ht, JL_getElem]
  rw [hsplit] at h1
  have hout := out_of_not_fails O ω _ _ (fun op hop => JL_rd J op (List.mem_of_mem_take hop)) _ h1
  rw [← cfg_eq] at hout
  have hpos := present O hbb ω _ _ _ hout
  have hposW := lt_of_lt_of_le hpos (ballCount_cfg_le O hbb ω J t _)
  rw [ballCount_pos_iff] at hposW
  rcases hposW with ⟨x, hx⟩ | ⟨j, hj⟩
  swap; · exact h2 j hj
  have hnot : ∀ k : Fin T, (k : ℕ) < t → x ∉ rds O b ω J k :=
    fun k hk hxk => h3 x hx k hk hxk
  have honly := onlyAt_cfg O hbb hb ω J (J t) x hx t (by omega) hnot
  obtain ⟨-, hxt⟩ := read_of_onlyAt O hbb ω _ _ _ x honly hout
  have hxT : x ∈ O.access 0 [] (.rd (J t)) (stT O b ω J) ω := by
    by_contra hc
    exact h4 (by simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, hx, hc⟩)
  apply hg
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [Rk_T]; exact hxT
  · rw [show ((t : ℕ)) = ((t : Fin T) : ℕ) from rfl, Rk_lt]
    rw [reads_one] at hxt; exact hxt
  · intro k hk
    rw [show k = ((⟨k, by omega⟩ : Fin T) : ℕ) from rfl, Rk_lt]
    exact hnot ⟨k, by omega⟩ hk

/-- Addresses in `Sset` at the end of the second stage were read in the second stage or make
the scheme err. -/
theorem Sset_bad (hbb : O.IsBallsInBins) (hb : Function.Injective b) (ω : R)
    (J : Fin T → Fin N₁) (j : Fin N₁) (hj : j ∈ Sset O b ω (stT O b ω J)) :
    (∃ x, (cfgW O b ω).mem x = some (Sum.inl (b j)) ∧ ∃ k : Fin T, x ∈ rds O b ω J k) ∨
    O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]) := by
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨x, hx, hxn⟩ := hj
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have honly := onlyAt_cfg O hbb hb ω J j x hx T le_rfl (fun k _ hk => h1 x hx k hk)
  have hout := out_of_not_fails O ω (JL J) [] (JL_rd J) j h2
  rw [← List.take_of_length_le (l := JL (B₁ := B₁) J) (i := T) (by simp [length_JL]),
    ← cfg_eq] at hout
  obtain ⟨-, hxr⟩ := read_of_onlyAt O hbb ω _ _ _ x honly hout
  rw [reads_one] at hxr
  exact hxn hxr

end Attack

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

/-- Right world: the guess is `0` for at most `p` choices of `t`. -/
theorem card_not_guess_le {N₂ : ℕ} (N₁ T p : ℕ) (tr : List (List (Fin N₂) × List (Fin N₂)))
    (hlen : (Rk N₁ tr T).length ≤ p) :
    (Finset.univ.filter (fun t : Fin T => ¬ guessT N₁ T t tr)).card ≤ p := by
  have heq : Finset.univ.filter (fun t : Fin T => ¬ guessT N₁ T t tr) =
      Finset.univ.filter (fun t : Fin T => ∃ a ∈ (Rk N₁ tr T).toFinset,
        a ∈ Rk N₁ tr t ∧ ∀ k < (t : ℕ), a ∉ Rk N₁ tr k) := by
    ext t; simp [guessT]
  rw [heq]
  have hw := card_witness_le (Rk N₁ tr T).toFinset
    (fun a (t : Fin T) => a ∈ Rk N₁ tr t ∧ ∀ k < (t : ℕ), a ∉ Rk N₁ tr k) ?_
  · exact hw.trans ((List.toFinset_card_le _).trans hlen)
  intro a t t' h h'
  rcases lt_trichotomy (t : ℕ) t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact Fin.ext heq
  · exact absurd h'.1 (h.2 t' hgt)

section Bounds
variable {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) {b : Fin N₁ → B₁} {T : ℕ}

theorem JL_take_update (J : Fin T → Fin N₁) (t : Fin T) (y : Fin N₁) (n : ℕ) (hn : n ≤ t) :
    (JL (B₁ := B₁) (Function.update J t y)).take n = (JL (B₁ := B₁) J).take n := by
  apply List.ext_getElem
  · simp [length_JL]
  · intro i h1 h2
    simp only [List.getElem_take, JL_getElem]
    simp only [List.length_take, length_JL] at h1
    rw [Function.update_of_ne]
    intro h; have := congrArg Fin.val h; simp at this; omega

theorem rds_update (ω : R) (J : Fin T → Fin N₁) (t k : Fin T) (hk : k < t) (y : Fin N₁) :
    rds O b ω (Function.update J t y) k = rds O b ω J k := by
  unfold rds cfg
  rw [JL_take_update J t y k (le_of_lt hk), Function.update_of_ne (ne_of_lt hk)]

theorem rds_length (p : ℕ) (hp : O.WorstCaseOverhead p) (ω : R) (J : Fin T → Fin N₁)
    (k : Fin T) : (rds O b ω J k).length ≤ p := by
  unfold rds; rw [← reads_one O (fun _ => none)]; exact hp.1 _ _ _ _

theorem card_U_le (p : ℕ) (hp : O.WorstCaseOverhead p) (ω : R) (J : Fin T → Fin N₁) :
    (Finset.univ.biUnion (fun k : Fin T => (rds O b ω J k).toFinset)).card ≤ T * p := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k : Fin T, (rds O b ω J k).toFinset.card ≤ ∑ _k : Fin T, p := by
        apply Finset.sum_le_sum; intro k _
        exact (List.toFinset_card_le _).trans (rds_length O p hp ω J k)
    _ = T * p := by simp

theorem card_fun_fin : Fintype.card (Fin T → Fin N₁) = N₁ ^ T := by simp

/-- Bad event 2: the test ball sits in a register after the first stage. -/
theorem card_E2 (hb : Function.Injective b) (ω : R) (t : Fin T) :
    N₁ * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      ∃ j, (cfgW O b ω).st.2 j = some (b (J t)))).card ≤ N₁ ^ T * r := by
  rw [Finset.card_filter]
  have h := sum_coord t (fun (_ : Fin T → Fin N₁) x =>
    if ∃ j, (cfgW O b ω).st.2 j = some (b x) then 1 else 0) (fun _ _ _ => rfl)
  simp only [Fintype.card_fin] at h
  rw [h]
  have hx : (Finset.univ.filter (fun x : Fin N₁ => ∃ j, (cfgW O b ω).st.2 j = some (b x))).card
      ≤ r := by
    have := card_witness_le (Finset.univ : Finset (Fin r))
      (fun j x => (cfgW O b ω).st.2 j = some (b x)) (by
        intro j x x' h1 h2; rw [h1] at h2; exact hb (Option.some.inj h2))
    simpa using this
  calc ∑ _J : Fin T → Fin N₁, ∑ x : Fin N₁,
        (if ∃ j, (cfgW O b ω).st.2 j = some (b x) then 1 else 0)
      ≤ ∑ _J : Fin T → Fin N₁, r := by
        apply Finset.sum_le_sum; intro J _
        rw [← Finset.card_filter]; exact hx
    _ = N₁ ^ T * r := by simp

/-- Bad event 3: the test ball's cell was read before step `t`. -/
theorem card_E3 (p : ℕ) (hp : O.WorstCaseOverhead p) (hb : Function.Injective b) (ω : R)
    (t : Fin T) :
    N₁ * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
        ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k)).card ≤ N₁ ^ T * (T * p) := by
  rw [Finset.card_filter]
  have h := sum_coord t (fun J x =>
    if ∃ y, (cfgW O b ω).mem y = some (Sum.inl (b x)) ∧
        ∃ k : Fin T, k < t ∧ y ∈ rds O b ω J k then 1 else 0) (by
      intro J z x
      congr 1
      apply propext
      constructor
      · rintro ⟨y, hy, k, hk, hyk⟩; exact ⟨y, hy, k, hk, by rwa [rds_update O ω J t k hk] at hyk⟩
      · rintro ⟨y, hy, k, hk, hyk⟩; exact ⟨y, hy, k, hk, by rwa [rds_update O ω J t k hk]⟩)
  simp only [Fintype.card_fin] at h
  rw [h]
  have hx : ∀ J : Fin T → Fin N₁, (Finset.univ.filter (fun x : Fin N₁ =>
      ∃ y, (cfgW O b ω).mem y = some (Sum.inl (b x)) ∧
        ∃ k : Fin T, k < t ∧ y ∈ rds O b ω J k)).card ≤ T * p := by
    intro J
    refine le_trans ?_ (card_U_le O (b := b) p hp ω J)
    have hw := card_witness_le (Finset.univ.biUnion (fun k : Fin T => (rds O b ω J k).toFinset))
      (fun y x => (cfgW O b ω).mem y = some (Sum.inl (b x))) (by
        intro y x x' h1 h2; rw [h1] at h2
        exact hb (Sum.inl.inj (Option.some.inj h2)))
    refine le_trans (Finset.card_le_card ?_) hw
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨y, hy, k, -, hyk⟩ := hx
    exact ⟨y, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, List.mem_toFinset.2 hyk⟩, hy⟩
  calc ∑ J : Fin T → Fin N₁, ∑ x : Fin N₁,
        (if ∃ y, (cfgW O b ω).mem y = some (Sum.inl (b x)) ∧
          ∃ k : Fin T, k < t ∧ y ∈ rds O b ω J k then 1 else 0)
      ≤ ∑ _J : Fin T → Fin N₁, T * p := by
        apply Finset.sum_le_sum; intro J _
        rw [← Finset.card_filter]; exact hx J
    _ = N₁ ^ T * (T * p) := by simp

/-- Size of `Sset` at the end of the second stage, via the bad events of `Sset_bad`. -/
theorem card_Sset_le (p : ℕ) (hp : O.WorstCaseOverhead p) (hbb : O.IsBallsInBins)
    (hb : Function.Injective b) (ω : R) (J : Fin T → Fin N₁) :
    (Sset O b ω (stT O b ω J)).card ≤ T * p + (Finset.univ.filter (fun j : Fin N₁ =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card := by
  have hsub : Sset O b ω (stT O b ω J) ⊆
      Finset.univ.filter (fun j : Fin N₁ => ∃ y ∈ Finset.univ.biUnion
          (fun k : Fin T => (rds O b ω J k).toFinset),
          (cfgW O b ω).mem y = some (Sum.inl (b j))) ∪
      Finset.univ.filter (fun j : Fin N₁ =>
        O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j])) := by
    intro j hj
    rcases Sset_bad O hbb hb ω J j hj with ⟨x, hx, k, hk⟩ | h
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, List.mem_toFinset.2 hk⟩, hx⟩
    · apply Finset.mem_union_right; simpa using h
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add_right
  refine le_trans ?_ (card_U_le O (b := b) p hp ω J)
  exact card_witness_le _ (fun y j => (cfgW O b ω).mem y = some (Sum.inl (b j))) (by
    intro y x x' h1 h2; rw [h1] at h2
    exact hb (Sum.inl.inj (Option.some.inj h2)))

/-- The number of hits of the end-of-stage `Sset`. -/
noncomputable def hits (ω : R) (J : Fin T → Fin N₁) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω (stT O b ω J))).card

/-- Pointwise split of `hits`. -/
theorem sum_hits_le (ω : R) (u : ℕ) :
    ∑ J : Fin T → Fin N₁, hits O (b := b) ω J ≤
      N₁ ^ T * u +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card +
      T * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card := by
  have hpt : ∀ J : Fin T → Fin N₁, hits O (b := b) ω J ≤ u +
      T * (if N₁ < 20 * (Sset O b ω (stT O b ω J)).card then 1 else 0) +
      T * (if 20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J
        then 1 else 0) := by
    intro J
    have hT : hits O (b := b) ω J ≤ T := by
      unfold hits
      exact (Finset.card_le_univ _).trans (by simp)
    by_cases h1 : N₁ < 20 * (Sset O b ω (stT O b ω J)).card
    · simp only [h1, if_true]; omega
    · by_cases h2 : u ≤ hits O (b := b) ω J
      · have : 20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ := by omega
        simp only [h1, if_false, this, h2, and_self, if_true]; omega
      · simp only [h1, if_false, h2, and_false]; omega
  refine (Finset.sum_le_sum (fun J _ => hpt J)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp

/-- Union bound over states plus the exponential-moment tail bound. -/
theorem card_tail (ω : R) (u : ℕ) :
    2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card ≤
      Fintype.card (BState m r B₁) * (N₁ + N₁ / 20) ^ T := by
  set good := Finset.univ.filter (fun st : BState m r B₁ => 20 * (Sset O b ω st).card ≤ N₁)
  have hsub : Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J) ⊆
      good.biUnion (fun st => Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)) := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    refine Finset.mem_biUnion.2 ⟨stT O b ω J, by simp [good, hJ.1], ?_⟩
    simpa [hits] using hJ.2
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_biUnion_le (s := good) (t := fun st => Finset.univ.filter
    (fun J : Fin T → Fin N₁ => u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)))
  have h3 : ∀ st ∈ good, 2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)).card ≤
      (N₁ + N₁ / 20) ^ T := by
    intro st hst
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hst
    have hm := card_le_pow_markov (fun J : Fin T → Fin N₁ =>
      (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card) u
    have hs := sum_two_pow_hits (ι := Fin T) (Sset O b ω st)
    simp only [Fintype.card_fin] at hs
    rw [mul_comm]
    refine hm.trans (hs.le.trans ?_)
    apply Nat.pow_le_pow_left
    have : (Sset O b ω st).card ≤ N₁ / 20 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    omega
  calc 2 ^ u * _ ≤ 2 ^ u * ∑ st ∈ good, (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)).card :=
        Nat.mul_le_mul_left _ (h1.trans h2)
    _ = ∑ st ∈ good, 2 ^ u * (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        u ≤ (Finset.univ.filter (fun t : Fin T => J t ∈ Sset O b ω st)).card)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _st ∈ good, (N₁ + N₁ / 20) ^ T := Finset.sum_le_sum h3
    _ = good.card * (N₁ + N₁ / 20) ^ T := by simp
    _ ≤ Fintype.card (BState m r B₁) * (N₁ + N₁ / 20) ^ T :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ _)

end Bounds

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

theorem sum_card_comm {α β : Type} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a x, Decidable (P a x)] :
    ∑ a : α, (Finset.univ.filter (fun x : β => P a x)).card =
      ∑ x : β, (Finset.univ.filter (fun a : α => P a x)).card := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

theorem sum3_swap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (P : α → β → γ → Prop)
    [∀ a x c, Decidable (P a x c)] :
    ∑ a : α, ∑ x : β, (Finset.univ.filter (fun c : γ => P a x c)).card =
      ∑ c : γ, ∑ x : β, (Finset.univ.filter (fun a : α => P a x c)).card := by
  simp only [Finset.card_filter]
  calc _ = ∑ a : α, ∑ c : γ, ∑ x : β, (if P a x c then 1 else 0) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c : γ, ∑ a : α, ∑ x : β, (if P a x c then 1 else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- The tail term is small. -/
theorem tail_real (s : ℝ) (cS : ℕ) (hc : 0 < cS) (hs : Real.log cS = s * Real.log 2)
    (T u : ℕ) (hu : T ≤ 4 * u + 3) (hsT : s ≤ ((T : ℝ) + 1) / 10 ^ 4) (hT : 10 ^ 6 ≤ T) :
    (cS : ℝ) * (21 / 20) ^ T ≤ 1 / 8 * 2 ^ u := by
  have hcpos : (0 : ℝ) < cS := by exact_mod_cast hc
  have hL : 0 < (cS : ℝ) * (21 / 20) ^ T := by positivity
  rw [← Real.log_le_log_iff hL (by positivity)]
  rw [Real.log_mul hcpos.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, hs]
  have h8 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [h8]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have h2120 : Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num); linarith
  have hTr : (10 : ℝ) ^ 6 ≤ T := by exact_mod_cast hT
  have hur : (T : ℝ) ≤ 4 * u + 3 := by exact_mod_cast hu
  have hlog2pos : 0 < Real.log 2 := by linarith
  have e1 : s * Real.log 2 ≤ ((T : ℝ) + 1) / 10 ^ 4 * Real.log 2 :=
    mul_le_mul_of_nonneg_right hsT hlog2pos.le
  have e2 : (T : ℝ) * Real.log (21 / 20) ≤ T * (1 / 20) :=
    mul_le_mul_of_nonneg_left h2120 (Nat.cast_nonneg _)
  have e3 : ((T : ℝ) - 3) / 4 * Real.log 2 ≤ (u : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog2pos.le
  have e4 : (T : ℝ) * 0.6931471803 ≤ T * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg _)
  have e5 : (T : ℝ) * Real.log 2 ≤ T * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2'.le (Nat.cast_nonneg _)
  nlinarith

/-- `r ≤ s` and `log |StSp| = s log 2`. -/
theorem stateSize_facts (m r : ℕ) (B₁ : Type) [Fintype B₁] (hB : 1 ≤ Fintype.card B₁) :
    0 < Fintype.card (BState m r B₁) ∧
    Real.log (Fintype.card (BState m r B₁)) = stateSize m r B₁ * Real.log 2 ∧
    (r : ℝ) ≤ stateSize m r B₁ := by
  have hcard : Fintype.card (BState m r B₁) = 2 ^ m * (Fintype.card B₁ + 1) ^ r := by
    simp [BState, Fintype.card_prod, Fintype.card_option]
  have hpos : 0 < Fintype.card (BState m r B₁) := by rw [hcard]; positivity
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hpos, ?_, ?_⟩
  · unfold stateSize Real.logb; field_simp
  · unfold stateSize
    have h2r : (2 : ℝ) ^ r ≤ Fintype.card (BState m r B₁) := by
      rw [hcard]; push_cast
      have h1 : (2 : ℝ) ^ r ≤ ((Fintype.card B₁ : ℝ) + 1) ^ r := by
        apply pow_le_pow_left₀ (by norm_num)
        have : (1 : ℝ) ≤ Fintype.card B₁ := by exact_mod_cast hB
        linarith
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) r]
    calc (r : ℝ) = Real.logb 2 (2 ^ r) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 (Fintype.card (BState m r B₁)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2r

section MainProof
variable {B₁ R : Type} [Fintype B₁] [Fintype R] {N₁ N₂ m r w₂ : ℕ}
variable (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) {b : Fin N₁ → B₁} {T : ℕ}

theorem card_notG (p : ℕ) (hp : O.WorstCaseOverhead p) (hbb : O.IsBallsInBins)
    (hb : Function.Injective b) (hN : 0 < N₁) (hTp : 100 * (T * p) ≤ N₁) (J : Fin T → Fin N₁)
    (hcorJ : ∀ j : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card : ℝ) ≤
        0.001 * Fintype.card R) :
    ((Finset.univ.filter (fun ω : R => N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) ≤
      0.025 * Fintype.card R := by
  set F : R → ℕ := fun ω => (Finset.univ.filter (fun j : Fin N₁ =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card with hF
  have hsub : Finset.univ.filter (fun ω : R => N₁ < 20 * (Sset O b ω (stT O b ω J)).card) ⊆
      Finset.univ.filter (fun ω : R => N₁ < 25 * F ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have := card_Sset_le O p hp hbb hb ω J
    simp only [hF]
    omega
  have hmk : (Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card * N₁ ≤ ∑ ω, 25 * F ω := by
    calc _ = ∑ ω ∈ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω), N₁ := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : R => N₁ < 25 * F ω), 25 * F ω := by
          apply Finset.sum_le_sum; intro ω hω
          simp only [Finset.mem_filter] at hω; omega
      _ ≤ ∑ ω, 25 * F ω := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum : ∑ ω, F ω = ∑ j : Fin N₁, (Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card :=
    sum_card_comm (fun ω j => O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))
  rw [← Finset.mul_sum, hsum] at hmk
  have h1 : ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) * N₁ ≤
      25 * ∑ j : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card : ℝ) := by
    exact_mod_cast hmk
  have h2 : ∑ j : Fin N₁, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd j]))).card : ℝ) ≤
      N₁ * (0.001 * Fintype.card R) := by
    calc _ ≤ ∑ _j : Fin N₁, 0.001 * (Fintype.card R : ℝ) := Finset.sum_le_sum (fun j _ => hcorJ j)
      _ = _ := by simp
  have h3 := Finset.card_le_card hsub
  have hNr : (0:ℝ) < N₁ := by exact_mod_cast hN
  have h4 : ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) * N₁ ≤
      (0.025 * Fintype.card R) * N₁ := by nlinarith
  calc _ ≤ ((Finset.univ.filter (fun ω : R => N₁ < 25 * F ω)).card : ℝ) := by exact_mod_cast h3
    _ ≤ _ := le_of_mul_le_mul_right h4 hNr

theorem card_G_real (ω : R) (u : ℕ)
    (htail : (Fintype.card (BState m r B₁) : ℝ) * (21 / 20) ^ T ≤ 1 / 8 * 2 ^ u) :
    ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card : ℝ) ≤
      1 / 8 * (N₁ : ℝ) ^ T := by
  have h := card_tail O (b := b) (T := T) ω u
  set X := (Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card with hX
  set c := Fintype.card (BState m r B₁) with hc
  have hr : (2 : ℝ) ^ u * (X : ℝ) ≤ (c : ℝ) * ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T := by
    exact_mod_cast h
  have h20 : ((N₁ / 20 : ℕ) : ℝ) ≤ (N₁ : ℝ) / 20 := Nat.cast_div_le
  have hpow : ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T ≤ (21 / 20) ^ T * (N₁ : ℝ) ^ T := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (N₁ : ℝ) ^ T := by positivity
  have h3 : (2 : ℝ) ^ u * (X : ℝ) ≤ (2 : ℝ) ^ u * (1 / 8 * (N₁ : ℝ) ^ T) := by
    calc (2 : ℝ) ^ u * (X : ℝ) ≤ (c : ℝ) * ((N₁ : ℝ) + ((N₁ / 20 : ℕ) : ℝ)) ^ T := hr
      _ ≤ (c : ℝ) * ((21 / 20) ^ T * (N₁ : ℝ) ^ T) := mul_le_mul_of_nonneg_left hpow hc0
      _ = ((c : ℝ) * (21 / 20) ^ T) * (N₁ : ℝ) ^ T := by ring
      _ ≤ (1 / 8 * 2 ^ u) * (N₁ : ℝ) ^ T := mul_le_mul_of_nonneg_right htail hN0
      _ = (2 : ℝ) ^ u * (1 / 8 * (N₁ : ℝ) ^ T) := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

end MainProof

/-- Queries of the deterministic adversary indexed by `(J, t, j)`. -/
def qsA {N₁ : ℕ} {B₁ : Type} (b : Fin N₁ → B₁) {T : ℕ} (J : Fin T → Fin N₁) (t : Fin T)
    (j : Fin N₁) : List (QPair N₁ B₁) :=
  (List.finRange N₁).map (fun i => QPair.wr i (b i) i (b i)) ++
    List.ofFn (fun k => QPair.rd (J k) (J k)) ++ [QPair.rd (J t) j]

theorem qsA_pick {N₁ : ℕ} {B₁ : Type} (b : Fin N₁ → B₁) {T : ℕ} (J : Fin T → Fin N₁) (t : Fin T)
    (j : Fin N₁) (β : Bool) :
    (qsA b J t j).map (fun q => q.pick β) = Wops b ++ JL J ++ [Op.rd (if β then j else J t)] := by
  cases β <;> simp [qsA, Wops, JL, QPair.pick, List.map_ofFn, Function.comp_def]

end OneRoundORAM


namespace OneRoundORAM
open Classical
set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000 in
theorem main_aux {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R] (N₁ N₂ m r w₂ p : ℕ)
    (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (hB : N₁ ≤ Fintype.card B₁)
    (hp : O.WorstCaseOverhead p) (hp1 : 1 ≤ p) (hpC : (p : ℝ) < 1 / 10 ^ 6 * Real.sqrt N₁)
    (hcor : ∀ ops, O.corAdv ops < 0.001)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.4)
    (hps : (p : ℝ) * stateSize m r B₁ < 1 / 10 ^ 6 * N₁) : False := by
  ------------------------------------------------------------------ numerics
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hNr0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hsq : (p : ℝ) ^ 2 < 1 / 10 ^ 12 * N₁ := by
    have h0 : (0 : ℝ) ≤ p := by linarith
    have := pow_lt_pow_left₀ hpC h0 (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt hNr0] at this
    norm_num at this ⊢; linarith
  have hN : 0 < N₁ := by
    have : (0 : ℝ) < N₁ := by nlinarith
    exact_mod_cast this
  set T := N₁ / (100 * p) with hTdef
  set u := T / 4 with hudef
  have hT1 : 100 * p * T ≤ N₁ := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hT2 : N₁ < 100 * p * (T + 1) := by
    have h := Nat.div_add_mod N₁ (100 * p)
    have h' := Nat.mod_lt N₁ (show 100 * p > 0 by positivity)
    rw [← hTdef] at h
    nlinarith
  have hu1 : 4 * u ≤ T := by omega
  have hu2 : T ≤ 4 * u + 3 := by omega
  have hT2r : (N₁ : ℝ) < 100 * p * (T + 1) := by exact_mod_cast hT2
  have hT1r : 100 * (p : ℝ) * T ≤ N₁ := by exact_mod_cast hT1
  have hTp : (10 : ℝ) ^ 10 * p < T + 1 := by
    have h1 : (10 : ℝ) ^ 12 * p ^ 2 < 100 * p * (T + 1) := by nlinarith
    have h2 : (100 * p) * ((10 : ℝ) ^ 10 * p) < (100 * p) * (T + 1) := by nlinarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  have hTbig : 10 ^ 6 ≤ T := by
    have : (10 : ℝ) ^ 6 ≤ T := by nlinarith
    exact_mod_cast this
  have hTr : (10 : ℝ) ^ 6 ≤ T := by exact_mod_cast hTbig
  have hpT : (p : ℝ) ≤ 0.001 * T := by nlinarith
  ------------------------------------------------------------------ state size
  obtain ⟨hcS, hlogS, hrs⟩ := stateSize_facts m r B₁ (by omega)
  set s := stateSize m r B₁ with hsdef
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg r) hrs
  have hsT : s ≤ ((T : ℝ) + 1) / 10 ^ 4 := by
    have h1 : (p : ℝ) * s < p * (((T : ℝ) + 1) / 10 ^ 4) := by nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left h1 (by linarith))
  have hrN : (r : ℝ) ≤ 0.001 * N₁ := by
    have : (r : ℝ) ≤ p * s := by nlinarith
    nlinarith
  have htail := tail_real s _ hcS hlogS T u hu2 hsT hTbig
  ------------------------------------------------------------------ balls
  set e : Fin N₁ ↪ B₁ := (Fin.castLEEmb hB).trans (Fintype.equivFin B₁).symm.toEmbedding
  set b : Fin N₁ → B₁ := ⇑e with hbdef
  have hb : Function.Injective b := e.injective
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hcount : ∀ ops, ((Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) ops)).card : ℝ) ≤ 0.001 * Fintype.card R := by
    intro ops
    have h := hcor ops
    unfold Scheme.corAdv prob at h
    rw [div_lt_iff₀ hR] at h
    linarith
  ------------------------------------------------------------------ obliviousness: lower bound
  set cL : (Fin T → Fin N₁) → Fin T → ℕ := fun J t => (Finset.univ.filter (fun ω : R =>
      guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd (J t)])))).card with hcL
  have hlow : ∀ J : Fin T → Fin N₁,
      (Fintype.card R : ℝ) * (0.6 * T - p) ≤ ∑ t : Fin T, (cL J t : ℝ) := by
    intro J
    set cR : Fin T → Fin N₁ → ℕ := fun t j => (Finset.univ.filter (fun ω : R =>
      guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd j])))).card with hcR
    have hadv : ∀ t j, (cR t j : ℝ) - cL J t ≤ 0.4 * Fintype.card R := by
      intro t j
      have h := hobl ⟨qsA b J t j, guessT N₁ T t⟩
      unfold Scheme.oblAdv Scheme.oblProb prob at h
      simp only [qsA_pick, if_true, Bool.false_eq_true, if_false] at h
      rw [← sub_div, div_lt_iff₀ hR] at h
      exact le_of_lt h
    have hRt : ∀ j, (Fintype.card R : ℝ) * (T - p) ≤ ∑ t : Fin T, (cR t j : ℝ) := by
      intro j
      have hc : ∑ t : Fin T, cR t j = ∑ ω : R, (Finset.univ.filter (fun t : Fin T =>
          guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd j])))).card :=
        sum_card_comm (fun (t : Fin T) (ω : R) =>
          guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd j])))
      have hpt : ∀ ω : R, T ≤ (Finset.univ.filter (fun t : Fin T =>
          guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd j])))).card + p := by
        intro ω
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin T)))
          (fun t : Fin T => guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd j])))
        have h2 := card_not_guess_le N₁ T p (O.transcript ω (Wops b ++ JL J ++ [Op.rd j]))
          (Rk_length O p hp ω _ T)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      have hsum : ∑ _ω : R, T ≤ ∑ t : Fin T, cR t j + Fintype.card R * p := by
        rw [hc]
        calc ∑ _ω : R, T ≤ ∑ ω : R, ((Finset.univ.filter (fun t : Fin T =>
            guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd j])))).card + p) :=
              Finset.sum_le_sum (fun ω _ => hpt ω)
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      have : (Fintype.card R : ℝ) * T ≤ ∑ t : Fin T, (cR t j : ℝ) + Fintype.card R * p := by
        exact_mod_cast hsum
      linarith
    have hsum1 : ∑ t : Fin T, ∑ j : Fin N₁, ((cR t j : ℝ) - cL J t) ≤
        ∑ _t : Fin T, ∑ _j : Fin N₁, 0.4 * (Fintype.card R : ℝ) :=
      Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun j _ => hadv t j))
    have heq : ∑ t : Fin T, ∑ j : Fin N₁, ((cR t j : ℝ) - cL J t) =
        ∑ j : Fin N₁, ∑ t : Fin T, (cR t j : ℝ) - N₁ * ∑ t : Fin T, (cL J t : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [heq] at hsum1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
    have hB : (N₁ : ℝ) * (Fintype.card R * (T - p)) ≤ ∑ j : Fin N₁, ∑ t : Fin T, (cR t j : ℝ) := by
      calc (N₁ : ℝ) * (Fintype.card R * (T - p)) = ∑ _j : Fin N₁, (Fintype.card R : ℝ) * (T - p) := by
            simp
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hRt j)
    have hNr : (0 : ℝ) < N₁ := by exact_mod_cast hN
    have : (N₁ : ℝ) * ((Fintype.card R : ℝ) * (0.6 * T - p)) ≤ N₁ * ∑ t : Fin T, (cL J t : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_left this hNr
  ------------------------------------------------------------------ left world: upper bound
  set e1 : (Fin T → Fin N₁) → Fin T → ℕ := fun J t => (Finset.univ.filter (fun ω : R =>
      O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd (J t)]))).card with he1
  set e2 : (Fin T → Fin N₁) → Fin T → ℕ := fun J t => (Finset.univ.filter (fun ω : R =>
      ∃ j, (cfgW O b ω).st.2 j = some (b (J t)))).card with he2
  set e3 : (Fin T → Fin N₁) → Fin T → ℕ := fun J t => (Finset.univ.filter (fun ω : R =>
      ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
        ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k)).card with he3
  set e4 : (Fin T → Fin N₁) → Fin T → ℕ := fun J t => (Finset.univ.filter (fun ω : R =>
      J t ∈ Sset O b ω (stT O b ω J))).card with he4
  have hpt : ∀ J t, cL J t ≤ e1 J t + e2 J t + e3 J t + e4 J t := by
    intro J t
    have hsub : Finset.univ.filter (fun ω : R =>
        guessT N₁ T t (O.transcript ω (Wops b ++ JL J ++ [Op.rd (J t)]))) ⊆
        Finset.univ.filter (fun ω : R =>
          O.failsFrom ω O.initConfig (fun _ => none) (Wops b ++ JL J ++ [Op.rd (J t)])) ∪
        (Finset.univ.filter (fun ω : R => ∃ j, (cfgW O b ω).st.2 j = some (b (J t))) ∪
        (Finset.univ.filter (fun ω : R => ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
            ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k) ∪
          Finset.univ.filter (fun ω : R => J t ∈ Sset O b ω (stT O b ω J)))) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      exact left_bad O hbb hb ω J t hω
    have h := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    simp only [hcL, he1, he2, he3, he4]
    omega
  set P : ℝ := (N₁ : ℝ) ^ T with hP
  have hPpos : 0 < P := by positivity
  have hcardJ : Fintype.card (Fin T → Fin N₁) = N₁ ^ T := by simp
  -- event 1
  have hZ1 : ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e1 J t : ℝ) ≤
      P * (T * (0.001 * Fintype.card R)) := by
    calc _ ≤ ∑ _J : Fin T → Fin N₁, ∑ _t : Fin T, 0.001 * (Fintype.card R : ℝ) :=
          Finset.sum_le_sum (fun J _ => Finset.sum_le_sum (fun t _ => hcount _))
      _ = _ := by simp [hP]
  -- event 2
  have hZ2n : N₁ * ∑ J : Fin T → Fin N₁, ∑ t : Fin T, e2 J t ≤
      Fintype.card R * (T * (N₁ ^ T * r)) := by
    have hs := sum3_swap (fun (J : Fin T → Fin N₁) (t : Fin T) (ω : R) =>
      ∃ j, (cfgW O b ω).st.2 j = some (b (J t)))
    simp only [he2]
    rw [hs, Finset.mul_sum]
    calc _ ≤ ∑ _ω : R, ∑ _t : Fin T, N₁ ^ T * r := by
          apply Finset.sum_le_sum; intro ω _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro t _
          exact card_E2 O hb ω t
      _ = _ := by simp
  have hZ2 : (N₁ : ℝ) * ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e2 J t : ℝ) ≤
      Fintype.card R * (T * (P * r)) := by
    rw [hP]; exact_mod_cast hZ2n
  -- event 3
  have hZ3n : N₁ * ∑ J : Fin T → Fin N₁, ∑ t : Fin T, e3 J t ≤
      Fintype.card R * (T * (N₁ ^ T * (T * p))) := by
    have hs := sum3_swap (fun (J : Fin T → Fin N₁) (t : Fin T) (ω : R) =>
      ∃ x, (cfgW O b ω).mem x = some (Sum.inl (b (J t))) ∧
        ∃ k : Fin T, k < t ∧ x ∈ rds O b ω J k)
    simp only [he3]
    rw [hs, Finset.mul_sum]
    calc _ ≤ ∑ _ω : R, ∑ _t : Fin T, N₁ ^ T * (T * p) := by
          apply Finset.sum_le_sum; intro ω _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro t _
          exact card_E3 O p hp hb ω t
      _ = _ := by simp
  have hZ3 : (N₁ : ℝ) * ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e3 J t : ℝ) ≤
      Fintype.card R * (T * (P * (T * p))) := by
    rw [hP]; exact_mod_cast hZ3n
  -- event 4
  have hZ4eq : ∑ J : Fin T → Fin N₁, ∑ t : Fin T, e4 J t =
      ∑ ω : R, ∑ J : Fin T → Fin N₁, hits O (b := b) ω J := by
    simp only [he4]
    rw [Finset.sum_congr rfl (fun J _ => sum_card_comm (fun (t : Fin T) (ω : R) =>
      J t ∈ Sset O b ω (stT O b ω J)))]
    rw [Finset.sum_comm]
    rfl
  have hG1 : ∑ ω : R, ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) ≤ P * (0.025 * Fintype.card R) := by
    have hs := sum_card_comm (fun (ω : R) (J : Fin T → Fin N₁) =>
      N₁ < 20 * (Sset O b ω (stT O b ω J)).card)
    have hs' : ∑ ω : R, ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
        N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) =
        ∑ J : Fin T → Fin N₁, ((Finset.univ.filter (fun ω : R =>
        N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) := by exact_mod_cast hs
    rw [hs']
    calc _ ≤ ∑ _J : Fin T → Fin N₁, 0.025 * (Fintype.card R : ℝ) := by
          apply Finset.sum_le_sum; intro J _
          exact card_notG O p hp hbb hb hN (by nlinarith [hT1]) J (fun j => hcount _)
      _ = _ := by simp [hP]
  have hG2 : ∀ ω : R, ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
      20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card : ℝ) ≤
      1 / 8 * P := fun ω => by rw [hP]; exact card_G_real O ω u htail
  have hZ4 : ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e4 J t : ℝ) ≤
      Fintype.card R * (P * u) + T * (P * (0.025 * Fintype.card R)) +
        T * (Fintype.card R * (1 / 8 * P)) := by
    have h1 : ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e4 J t : ℝ) =
        ∑ ω : R, ∑ J : Fin T → Fin N₁, (hits O (b := b) ω J : ℝ) := by exact_mod_cast hZ4eq
    rw [h1]
    have h2 : ∀ ω : R, ∑ J : Fin T → Fin N₁, (hits O (b := b) ω J : ℝ) ≤
        P * u + T * ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
          N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) +
        T * (1 / 8 * P) := by
      intro ω
      have h := sum_hits_le O (b := b) (T := T) ω u
      have hr : ∑ J : Fin T → Fin N₁, (hits O (b := b) ω J : ℝ) ≤
          P * u + T * ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
            N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) +
          T * ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
            20 * (Sset O b ω (stT O b ω J)).card ≤ N₁ ∧ u ≤ hits O (b := b) ω J)).card : ℝ) := by
        rw [hP]; exact_mod_cast h
      have := hG2 ω
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      nlinarith
    calc _ ≤ ∑ ω : R, (P * u + T * ((Finset.univ.filter (fun J : Fin T → Fin N₁ =>
          N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) + T * (1 / 8 * P)) :=
          Finset.sum_le_sum (fun ω _ => h2 ω)
      _ = Fintype.card R * (P * u) + T * ∑ ω : R, ((Finset.univ.filter
          (fun J : Fin T → Fin N₁ => N₁ < 20 * (Sset O b ω (stT O b ω J)).card)).card : ℝ) +
          T * (Fintype.card R * (1 / 8 * P)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hG1 hT0]
  ------------------------------------------------------------------ combine
  have hZL : ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (cL J t : ℝ) ≤
      ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e1 J t : ℝ) +
      ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e2 J t : ℝ) +
      ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e3 J t : ℝ) +
      ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e4 J t : ℝ) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro J _
    apply Finset.sum_le_sum; intro t _
    exact_mod_cast hpt J t
  have hLow : P * (Fintype.card R * (0.6 * T - p)) ≤
      ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (cL J t : ℝ) := by
    calc P * (Fintype.card R * (0.6 * T - p)) =
          ∑ _J : Fin T → Fin N₁, (Fintype.card R : ℝ) * (0.6 * T - p) := by simp [hP]
      _ ≤ _ := Finset.sum_le_sum (fun J _ => hlow J)
  set K : ℝ := P * Fintype.card R * T with hK
  have hTpos : (0 : ℝ) < T := by linarith
  have hKpos : 0 < K := by positivity
  set Z2 := ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e2 J t : ℝ)
  set Z3 := ∑ J : Fin T → Fin N₁, ∑ t : Fin T, (e3 J t : ℝ)
  have hNr : (0 : ℝ) < N₁ := by exact_mod_cast hN
  have hZ2' : Z2 ≤ 0.001 * K := by
    have : (N₁ : ℝ) * Z2 ≤ N₁ * (0.001 * K) := by
      calc (N₁ : ℝ) * Z2 ≤ Fintype.card R * (T * (P * r)) := hZ2
        _ ≤ Fintype.card R * (T * (P * (0.001 * N₁))) := by gcongr
        _ = N₁ * (0.001 * K) := by rw [hK]; ring
    exact le_of_mul_le_mul_left this hNr
  have hZ3' : Z3 ≤ 0.01 * K := by
    have hTp' : (T : ℝ) * p ≤ 0.01 * N₁ := by nlinarith
    have : (N₁ : ℝ) * Z3 ≤ N₁ * (0.01 * K) := by
      calc (N₁ : ℝ) * Z3 ≤ Fintype.card R * (T * (P * (T * p))) := hZ3
        _ ≤ Fintype.card R * (T * (P * (0.01 * N₁))) := by gcongr
        _ = N₁ * (0.01 * K) := by rw [hK]; ring
    exact le_of_mul_le_mul_left this hNr
  have hu' : (u : ℝ) ≤ T / 4 := by
    have : ((4 * u : ℕ) : ℝ) ≤ T := by exact_mod_cast hu1
    push_cast at this; linarith
  have hPR : 0 < P * Fintype.card R := by positivity
  have hA1 : Fintype.card R * (P * u) ≤ 0.25 * K := by
    rw [hK]; nlinarith [mul_le_mul_of_nonneg_left hu' hPR.le]
  have hA2 : P * (Fintype.card R * p) ≤ 0.001 * K := by
    rw [hK]; nlinarith [mul_le_mul_of_nonneg_left hpT hPR.le]
  have hA3 : P * (T * (0.001 * Fintype.card R)) = 0.001 * K := by rw [hK]; ring
  have hA4 : T * (P * (0.025 * Fintype.card R)) = 0.025 * K := by rw [hK]; ring
  have hA5 : T * (Fintype.card R * (1 / 8 * P)) = 1 / 8 * K := by rw [hK]; ring
  have hA6 : P * (Fintype.card R * (0.6 * T - p)) = 0.6 * K - P * (Fintype.card R * p) := by
    rw [hK]; ring
  linarith

end OneRoundORAM

open OneRoundORAM in
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R] (N₁ N₂ m r w₂ p : ℕ)
      (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂),
      O.IsBallsInBins → N₁ ≤ Fintype.card B₁ → 10 ^ 6 ≤ N₁ →
      O.WorstCaseOverhead p → 1 ≤ p → (p : ℝ) < C * Real.sqrt N₁ →
      (∀ ops, O.corAdv ops < 0.001) →
      (∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.4) →
      C * N₁ ≤ p * stateSize m r B₁ := by
  refine ⟨1 / 10 ^ 6, by norm_num, ?_⟩
  intro B₁ R _ _ _ N₁ N₂ m r w₂ p O hbb hB _ hp hp1 hpC hcor hobl
  by_contra h
  push Not at h
  exact main_aux N₁ N₂ m r w₂ p O hbb hB hp hp1 hpC hcor hobl (by linarith)

