-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.att_split_program
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:06:03.525147+00:00
-- url     : https://prove2.me/submissions/253dd884-da6a-46cf-8fa2-29a6e820d978

import Mathlib
import Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction

/-!
# C32 part A: a cost-bounded Hoare logic for deterministic RAM code

All memory words are kept below a word length `W` (`Bnd W`); every instruction then costs at most
`κ W = (W + 2)²`, so costs become instruction counts. Registers are the cells `< 64`; arrays
`j < 16` live at the constant base `64`, element `i` of array `j` at `ad j i = 64 + 16 i + j`.
-/

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

abbrev Mem := ℕ → ℤ

def κ (W : ℕ) : ℕ := (W + 2) ^ 2

def Bnd (W : ℕ) (m : Mem) : Prop := 8 ≤ W ∧ ∀ a, wordLen (m a) ≤ W

/-- Hoare triple with an instruction budget `T` (each instruction charged `κ W`). -/
def HT (W : ℕ) (B : Block) (P : Mem → Prop) (Q : Mem → Mem → Prop) (T : ℕ) : Prop :=
  Spec blankTape B (fun c => Bnd W c.mem ∧ P c.mem)
    (fun c c' => Bnd W c'.mem ∧ Q c.mem c'.mem ∧ c'.cost ≤ c.cost + T * κ W)

/-! ## Memory semantics of non-jump instructions -/

def mexec : Instr → Mem → Mem
  | .const d v, m => Function.update m d v
  | .add d a b, m => Function.update m d (m a + m b)
  | .sub d a b, m => Function.update m d (m a - m b)
  | .mul d a b, m => Function.update m d (m a * m b)
  | .div d a b, m => Function.update m d (m a / m b)
  | .mod d a b, m => Function.update m d (m a % m b)
  | .load d a, m => Function.update m d (m (m a).natAbs)
  | .store a s, m => Function.update m (m a).natAbs (m s)
  | _, m => m

/-- Side conditions of one instruction: direct addresses are registers, values stay in `W`. -/
def IOK (W : ℕ) : Instr → Mem → Prop
  | .const d v, _ => d < 64 ∧ wordLen v ≤ W
  | .add d a b, m => d < 64 ∧ a < 64 ∧ b < 64 ∧ wordLen (m a + m b) ≤ W
  | .sub d a b, m => d < 64 ∧ a < 64 ∧ b < 64 ∧ wordLen (m a - m b) ≤ W
  | .mul d a b, m => d < 64 ∧ a < 64 ∧ b < 64 ∧ wordLen (m a * m b) ≤ W
  | .div d a b, _ => d < 64 ∧ a < 64 ∧ b < 64
  | .mod d a b, _ => d < 64 ∧ a < 64 ∧ b < 64
  | .load d a, _ => d < 64 ∧ a < 64
  | .store a s, _ => a < 64 ∧ s < 64
  | _, _ => False

def mexecs : List Instr → Mem → Mem
  | [], m => m
  | i :: is, m => mexecs is (mexec i m)

def OKs (W : ℕ) : List Instr → Mem → Prop
  | [], _ => True
  | i :: is, m => IOK W i m ∧ OKs W is (mexec i m)

@[simp] theorem mexecs_nil (m : Mem) : mexecs [] m = m := rfl
@[simp] theorem mexecs_cons (i : Instr) (is : List Instr) (m : Mem) :
    mexecs (i :: is) m = mexecs is (mexec i m) := rfl
@[simp] theorem OKs_nil (W : ℕ) (m : Mem) : OKs W [] m = True := rfl
@[simp] theorem OKs_cons (W : ℕ) (i : Instr) (is : List Instr) (m : Mem) :
    OKs W (i :: is) m = (IOK W i m ∧ OKs W is (mexec i m)) := rfl

theorem mexecs_append (l₁ l₂ : List Instr) (m : Mem) :
    mexecs (l₁ ++ l₂) m = mexecs l₂ (mexecs l₁ m) := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons i l ih => exact ih _

theorem OKs_append (W : ℕ) (l₁ l₂ : List Instr) (m : Mem) :
    OKs W (l₁ ++ l₂) m ↔ OKs W l₁ m ∧ OKs W l₂ (mexecs l₁ m) := by
  induction l₁ generalizing m with
  | nil => simp
  | cons i l ih => simp only [List.cons_append, OKs_cons, mexecs_cons, ih, and_assoc]

theorem adrLen_le7 {d : ℕ} (h : d < 64) : adrLen d ≤ 7 := by
  unfold adrLen wordLen
  have := Nat.size_le.2 (show d < 2 ^ 6 by omega)
  simp only [Int.natAbs_natCast]; omega

theorem bnd_update {W : ℕ} {m : Mem} (h : Bnd W m) (d : ℕ) {v : ℤ} (hv : wordLen v ≤ W) :
    Bnd W (Function.update m d v) := by
  refine ⟨h.1, fun a => ?_⟩
  by_cases ha : a = d
  · subst ha; simpa using hv
  · rw [Function.update_of_ne ha]; exact h.2 a

theorem κ_ge {W : ℕ} (h : 8 ≤ W) : 2 * W + 22 ≤ κ W ∧ W * W + 22 ≤ κ W := by
  unfold κ; constructor <;> nlinarith

theorem IOK.nonJump {W : ℕ} {i : Instr} {m : Mem} (h : IOK W i m) : i.NonJump := by
  cases i <;> simp_all [IOK, Instr.NonJump]

theorem exec_ok {W : ℕ} {i : Instr} {c : Config} (hB : Bnd W c.mem) (hi : IOK W i c.mem) :
    (exec i blankTape c).mem = mexec i c.mem ∧ (exec i blankTape c).cost ≤ c.cost + κ W ∧
      Bnd W (mexec i c.mem) := by
  obtain ⟨hW8, hb⟩ := hB
  obtain ⟨k1, k2⟩ := κ_ge hW8
  cases i with
  | const d v =>
    obtain ⟨hd, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]; have := adrLen_le7 hd; omega
  | add d a b =>
    obtain ⟨hd, ha, hb2, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := hb a; have := hb b; omega
  | sub d a b =>
    obtain ⟨hd, ha, hb2, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := hb a; have := hb b; omega
  | mul d a b =>
    obtain ⟨hd, ha, hb2, hv⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d hv⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := Nat.mul_le_mul (hb a) (hb b); linarith
  | div d a b =>
    obtain ⟨hd, ha, hb2⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d ((wordLen_div_le _ _).trans (hb a))⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := Nat.mul_le_mul (hb a) (hb b); linarith
  | mod d a b =>
    obtain ⟨hd, ha, hb2⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d ((wordLen_mod_le _ _).trans (max_le (hb a) (hb b)))⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha; have := adrLen_le7 hb2
    have := Nat.mul_le_mul (hb a) (hb b); linarith
  | load d a =>
    obtain ⟨hd, ha⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ d (hb _)⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hd; have := adrLen_le7 ha
    have := hb a; have := hb (c.mem a).natAbs; omega
  | store a s =>
    obtain ⟨ha, hs⟩ := hi
    refine ⟨rfl, ?_, bnd_update ⟨hW8, hb⟩ _ (hb s)⟩
    simp only [exec, Config.write]
    have := adrLen_le7 hs; have := adrLen_le7 ha
    have := hb a; have := hb s; omega
  | jump t => exact absurd hi id
  | jumpPos r t => exact absurd hi id
  | rand d => exact absurd hi id

theorem execs_ok {W : ℕ} : ∀ (is : List Instr) (c : Config), Bnd W c.mem → OKs W is c.mem →
    (execs is blankTape c).mem = mexecs is c.mem ∧
      (execs is blankTape c).cost ≤ c.cost + is.length * κ W ∧ Bnd W (mexecs is c.mem)
  | [], c, hB, _ => ⟨rfl, by simp, hB⟩
  | i :: is, c, hB, ⟨hi, hs⟩ => by
    obtain ⟨e1, c1, b1⟩ := exec_ok hB hi
    have hs' : OKs W is (exec i blankTape c).mem := by rw [e1]; exact hs
    have b1' : Bnd W (exec i blankTape c).mem := by rw [e1]; exact b1
    obtain ⟨e2, c2, b2⟩ := execs_ok is _ b1' hs'
    rw [e1] at e2 b2
    refine ⟨e2, ?_, b2⟩
    simp only [execs_cons, List.length_cons]
    rw [Nat.add_mul]; omega

theorem OKs.nonJump {W : ℕ} : ∀ {is : List Instr} {m : Mem}, OKs W is m → ∀ i ∈ is, i.NonJump
  | [], _, _ => by simp
  | j :: is, _, ⟨hj, hs⟩ => by
    intro i hi
    rcases List.mem_cons.1 hi with h | h
    · subst h; exact hj.nonJump
    · exact hs.nonJump i h

/-! ## Triples -/

theorem ht_straight (W : ℕ) (is : List Instr) :
    HT W (Block.straight is) (OKs W is) (fun m m' => m' = mexecs is m) is.length := by
  intro P b hP c hc ⟨hB, hok⟩
  obtain ⟨c', hc', hr, hpost⟩ := spec_straight blankTape is hok.nonJump P b hP c hc trivial
  refine ⟨c', hc', hr, ?_⟩
  subst hpost
  obtain ⟨e, hcost, hb⟩ := execs_ok is c hB hok
  simp only
  rw [e]
  exact ⟨hb, rfl, hcost⟩

theorem HT.conseq {W : ℕ} {B : Block} {P P' : Mem → Prop} {Q Q' : Mem → Mem → Prop} {T T' : ℕ}
    (h : HT W B P Q T) (hP : ∀ m, P' m → P m) (hQ : ∀ m m', P' m → Q m m' → Q' m m')
    (hT : T ≤ T') : HT W B P' Q' T' := by
  refine Spec.conseq h (fun c _ ⟨hb, hp⟩ => ⟨hb, hP _ hp⟩) ?_
  intro c c' _ _ ⟨_, hp⟩ ⟨hb', hq, hc⟩
  refine ⟨hb', hQ _ _ hp hq, hc.trans ?_⟩
  have := Nat.mul_le_mul_right (κ W) hT
  omega

theorem HT.ofFix {W : ℕ} {B : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop} {T : ℕ}
    (h : ∀ m₀, P m₀ → HT W B (fun m => m = m₀) Q T) : HT W B P Q T := by
  intro Pr b hP c hc ⟨hb, hp⟩
  exact h c.mem hp Pr b hP c hc ⟨hb, rfl⟩

theorem HT.seq {W : ℕ} {B₁ B₂ : Block} {P P₂ : Mem → Prop} {Q₁ Q₂ : Mem → Mem → Prop}
    {T₁ T₂ : ℕ} (h₁ : HT W B₁ P Q₁ T₁) (h₂ : HT W B₂ P₂ Q₂ T₂)
    (hm : ∀ m m', P m → Q₁ m m' → P₂ m') :
    HT W (B₁.seq B₂) P (fun m m'' => ∃ m', Q₁ m m' ∧ Q₂ m' m'') (T₁ + T₂) := by
  have := spec_seq h₁ h₂ (fun c c' _ _ ⟨_, hp⟩ ⟨hb', hq, _⟩ => ⟨hb', hm _ _ hp hq⟩)
  refine Spec.conseq this (fun _ _ h => h) ?_
  intro c c'' _ _ _ ⟨c', _, ⟨_, hq₁, hc₁⟩, hb'', hq₂, hc₂⟩
  refine ⟨hb'', ⟨c'.mem, hq₁, hq₂⟩, ?_⟩
  rw [Nat.add_mul]; omega

/-- Sequencing when the first block is functional. -/
theorem HT.seqf {W : ℕ} {B₁ B₂ : Block} {P : Mem → Prop} {f : Mem → Mem}
    {Q₂ : Mem → Mem → Prop} {P₂ : Mem → Prop}
    {T₁ T₂ : ℕ} (h₁ : HT W B₁ P (fun m m' => m' = f m) T₁) (h₂ : HT W B₂ P₂ Q₂ T₂)
    (hm : ∀ m, P m → P₂ (f m)) :
    HT W (B₁.seq B₂) P (fun m m'' => Q₂ (f m) m'') (T₁ + T₂) := by
  refine (HT.seq h₁ h₂ (fun m m' hp h => by subst h; exact hm m hp)).conseq (fun _ h => h) ?_ le_rfl
  rintro m m'' _ ⟨m', rfl, h⟩; exact h

theorem HT.exists {W : ℕ} {B : Block} {α : Type} {P : α → Mem → Prop} {Q : Mem → Mem → Prop}
    {T : ℕ} (h : ∀ a, HT W B (P a) Q T) : HT W B (fun m => ∃ a, P a m) Q T := by
  intro Pr b hP c hc ⟨hb, a, hp⟩
  exact h a Pr b hP c hc ⟨hb, hp⟩

theorem testCost_le {W r : ℕ} {c : Config} (hr : r < 64) (hb : Bnd W c.mem) :
    testCost r c + 1 ≤ κ W := by
  unfold testCost
  have := adrLen_le7 hr; have := hb.2 r; have := κ_ge hb.1; omega

theorem HT.ite {W r : ℕ} (hr : r < 64) {B₁ B₂ : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop}
    {T : ℕ} (h₁ : HT W B₁ (fun m => P m ∧ 0 < m r) Q T)
    (h₂ : HT W B₂ (fun m => P m ∧ m r ≤ 0) Q T) : HT W (Block.ite r B₁ B₂) P Q (T + 1) := by
  have := spec_ite h₁ h₂ (pre := fun c => Bnd W c.mem ∧ P c.mem)
    (fun c _ ⟨hb, hp⟩ hpos => ⟨hb, hp, hpos⟩) (fun c _ ⟨hb, hp⟩ hneg => ⟨hb, hp, hneg⟩)
  refine Spec.conseq this (fun _ _ h => h) ?_
  intro c c' _ _ ⟨hb, _⟩ h
  have htc := testCost_le (c := c) hr hb
  rcases h with ⟨_, hb', hq, hc⟩ | ⟨_, c₂, _, ⟨hb', hq, hc⟩, rfl⟩
  · refine ⟨hb', hq, ?_⟩
    simp only [Config.tick_cost] at hc; rw [Nat.add_mul]; omega
  · refine ⟨hb', hq, ?_⟩
    simp only [Config.tick_cost] at hc ⊢; rw [Nat.add_mul]; omega

theorem HT.while {W r : ℕ} (hr : r < 64) {B : Block} {T : ℕ} (n : ℕ)
    (Inv : Mem → Mem → Prop) (μ : Mem → Mem → ℕ)
    (hbody : ∀ m₀, HT W B (fun m => Inv m₀ m ∧ 0 < m r)
      (fun m m' => Inv m₀ m' ∧ μ m₀ m' < μ m₀ m) T) :
    HT W (Block.while r B) (fun m => Inv m m ∧ μ m m ≤ n)
      (fun m m' => Inv m m' ∧ m' r ≤ 0) (n * (T + 2) + 1) := by
  intro Pr b hP c hc ⟨hB, hI, hμ⟩
  set X := (T + 2) * κ W with hX
  have hw := spec_while (ω := blankTape) (r := r) (B := B) (fun c' => c' = c)
    (fun c₀ c' => Bnd W c'.mem ∧ Inv c₀.mem c'.mem ∧
      c'.cost + μ c₀.mem c'.mem * X ≤ c₀.cost + μ c₀.mem c₀.mem * X)
    (fun c₀ c' => μ c₀.mem c'.mem)
    (by intro c' _ h; subst h; exact ⟨hB, hI, le_rfl⟩)
    (by
      intro c₀ c₁ _ ⟨hB₁, hI₁, hcost₁⟩ hpos
      have htc := testCost_le (c := c₁) hr hB₁
      refine Spec.conseq (hbody c₀.mem) ?_ ?_
      · intro c' _ h; subst h; exact ⟨hB₁, hI₁, hpos⟩
      · intro c' c'' _ _ h ⟨hB₂, ⟨hI₂, hμ₂⟩, hc₂⟩
        subst h
        simp only [Config.tick_mem, Config.tick_cost] at *
        refine ⟨⟨hB₂, hI₂, ?_⟩, hμ₂⟩
        have h3 : μ c₀.mem c''.mem * X + X ≤ μ c₀.mem c₁.mem * X := by
          have := Nat.mul_le_mul_right X (Nat.succ_le_of_lt hμ₂); rw [Nat.succ_mul] at this
          exact this
        have h4 : X = T * κ W + 2 * κ W := by rw [hX]; ring
        omega)
  obtain ⟨c', hc', hreach, cf, _, ⟨hBf, hIf, hcf⟩, hrf, rfl⟩ := hw Pr b hP c hc rfl
  refine ⟨_, hc', hreach, ?_⟩
  simp only [Config.tick_mem, Config.tick_cost]
  refine ⟨hBf, ⟨hIf, hrf⟩, ?_⟩
  have htc := testCost_le (c := cf) hr hBf
  have h5 : μ c.mem c.mem * X ≤ n * X := Nat.mul_le_mul_right X hμ
  have h6 : (n * (T + 2) + 1) * κ W = n * X + κ W := by rw [hX]; ring
  rw [h6]; omega

/-- Counted loop: `while mem[rc] > 0 do (B; mem[rc] := mem[rc] - mem[r1])`. -/
def forLoop (rc r1 : ℕ) (B : Block) : Block :=
  Block.while rc (B.seq (Block.straight [Instr.sub rc rc r1]))

theorem HT.for {W rc r1 : ℕ} (hrc : rc < 64) (hr1 : r1 < 64) (hne : rc ≠ r1) {B : Block}
    {T : ℕ} (n : ℕ) (hn : wordLen (n : ℤ) ≤ W) (I : Mem → ℕ → Mem → Prop)
    (hI : ∀ m₀ k m v, I m₀ k m → I m₀ k (Function.update m rc v))
    (hbody : ∀ m₀ k, k < n → HT W B (fun m => I m₀ k m ∧ m rc = ((n - k : ℕ) : ℤ) ∧ m r1 = 1)
      (fun m m' => I m₀ (k + 1) m' ∧ m' rc = m rc ∧ m' r1 = 1) T) :
    HT W (forLoop rc r1 B) (fun m => I m 0 m ∧ m rc = n ∧ m r1 = 1)
      (fun m m' => I m n m' ∧ m' rc = 0 ∧ m' r1 = 1) (n * (T + 3) + 1) := by
  have hw := HT.while (W := W) hrc (B := B.seq (Block.straight [Instr.sub rc rc r1]))
    (T := T + 1) n
    (fun m₀ m => ∃ k ≤ n, I m₀ k m ∧ m rc = ((n - k : ℕ) : ℤ) ∧ m r1 = 1)
    (fun _ m => (m rc).toNat) (by
      intro m₀
      refine HT.conseq (P := fun m => ∃ k, (k ≤ n ∧ I m₀ k m ∧ m rc = ((n - k : ℕ) : ℤ) ∧
        m r1 = 1) ∧ 0 < m rc) ?_ (fun m ⟨⟨k, h⟩, h'⟩ => ⟨k, h, h'⟩) (fun _ _ _ h => h) le_rfl
      refine HT.exists fun k => ?_
      refine HT.ofFix fun m₁ ⟨⟨hk, hIk, hrck, hr1k⟩, hpos⟩ => ?_
      have hkn : k < n := by rw [hrck] at hpos; omega
      refine HT.conseq (HT.seq (hbody m₀ k hkn) (ht_straight W [Instr.sub rc rc r1]) ?_)
        (fun m h => by subst h; exact ⟨hIk, hrck, hr1k⟩) ?_ (by simp)
      · intro m m' ⟨_, hrcm, _⟩ ⟨_, hrc', hr1'⟩
        simp only [OKs_cons, OKs_nil, IOK, and_true]
        refine ⟨hrc, hrc, hr1, ?_⟩
        rw [hrc', hr1', hrcm]
        refine le_trans (wordLen_mono ?_) hn
        omega
      · rintro m m'' rfl ⟨m', ⟨hI', hrc', hr1'⟩, rfl⟩
        simp only [mexecs_cons, mexecs_nil, mexec]
        refine ⟨⟨k + 1, hkn, hI _ _ _ _ hI', ?_, ?_⟩, ?_⟩
        · rw [Function.update_self, hrc', hr1', hrck]; omega
        · rw [Function.update_of_ne (Ne.symm hne), hr1']
        · rw [Function.update_self, hrc', hr1', hrck]; omega)
  refine hw.conseq ?_ ?_ (by
    have : n * (T + 1 + 2) + 1 = n * (T + 3) + 1 := by ring
    omega)
  · intro m ⟨hI0, hrc0, hr10⟩
    exact ⟨⟨0, Nat.zero_le _, hI0, by simpa using hrc0, hr10⟩, by rw [hrc0]; simp⟩
  · intro m m' _ ⟨⟨k, hk, hIk, hrck, hr1k⟩, hle⟩
    have : k = n := by rw [hrck] at hle; omega
    subst this
    exact ⟨hIk, by simpa using hrck, hr1k⟩

/-! ## Determinism -/

theorem noRand_forLoop {rc r1 : ℕ} {B : Block} (h : B.NoRand) : (forLoop rc r1 B).NoRand :=
  (h.seq (Block.noRand_straight (by simp))).while

/-! ## Arrays and frames -/
/-- From the start memory `m₀`, `B` ends in a memory satisfying `Q` within budget `T`. -/
def RQ (W : ℕ) (B : Block) (m₀ : Mem) (Q : Mem → Prop) (T : ℕ) : Prop :=
  HT W B (fun m => m = m₀) (fun _ m => Q m) T

theorem HT.ofRQ {W : ℕ} {B : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop} {T : ℕ}
    (h : ∀ m₀, P m₀ → RQ W B m₀ (Q m₀) T) : HT W B P Q T :=
  HT.ofFix fun m₀ hp => (h m₀ hp).conseq (fun _ h => h) (fun m m' hm hq => by subst hm; exact hq) le_rfl

theorem RQ.ofHT {W : ℕ} {B : Block} {P : Mem → Prop} {Q : Mem → Mem → Prop} {T : ℕ}
    (h : HT W B P Q T) {m₀ : Mem} (hp : P m₀) : RQ W B m₀ (Q m₀) T :=
  h.conseq (fun m hm => by subst hm; exact hp) (fun m m' hm hq => by subst hm; exact hq) le_rfl

theorem RQ.mono {W : ℕ} {B : Block} {m₀ : Mem} {Q Q' : Mem → Prop} {T T' : ℕ}
    (h : RQ W B m₀ Q T) (hQ : ∀ m, Q m → Q' m) (hT : T ≤ T') : RQ W B m₀ Q' T' :=
  HT.conseq h (fun _ h => h) (fun _ m' _ hq => hQ m' hq) hT

theorem RQ.seq {W : ℕ} {B₁ B₂ : Block} {m₀ : Mem} {Q₁ Q₂ : Mem → Prop} {T₁ T₂ : ℕ}
    (h₁ : RQ W B₁ m₀ Q₁ T₁) (h₂ : ∀ m, Q₁ m → RQ W B₂ m Q₂ T₂) :
    RQ W (B₁.seq B₂) m₀ Q₂ (T₁ + T₂) := by
  have := HT.seq (P₂ := Q₁) (Q₂ := fun _ m => Q₂ m) h₁
    (HT.ofRQ (P := Q₁) (Q := fun _ m => Q₂ m) fun m hm => h₂ m hm) (fun _ _ _ h => h)
  exact this.conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) le_rfl

theorem RQ.str {W : ℕ} {is : List Instr} {m₀ : Mem} {Q : Mem → Prop} {T : ℕ}
    (h : OKs W is m₀) (hQ : Q (mexecs is m₀)) (hT : is.length ≤ T) :
    RQ W (Block.straight is) m₀ Q T :=
  (ht_straight W is).conseq (fun m hm => by subst hm; exact h)
    (fun m m' hm h' => by subst hm; subst h'; exact hQ) hT

theorem RQ.ite {W r : ℕ} (hr : r < 64) {B₁ B₂ : Block} {m₀ : Mem} {Q : Mem → Prop} {T : ℕ}
    (h₁ : 0 < m₀ r → RQ W B₁ m₀ Q T) (h₂ : m₀ r ≤ 0 → RQ W B₂ m₀ Q T) :
    RQ W (Block.ite r B₁ B₂) m₀ Q (T + 1) :=
  HT.ite hr ((HT.ofRQ (P := fun m => m = m₀ ∧ 0 < m r) (Q := fun _ m => Q m) fun m ⟨hm, hp⟩ => by
      subst hm; exact h₁ hp).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    ((HT.ofRQ (P := fun m => m = m₀ ∧ m r ≤ 0) (Q := fun _ m => Q m) fun m ⟨hm, hp⟩ => by
      subst hm; exact h₂ hp).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)

theorem RQ.for {W rc r1 : ℕ} (hrc : rc < 64) (hr1 : r1 < 64) (hne : rc ≠ r1) {B : Block}
    {T : ℕ} (n : ℕ) (hn : wordLen (n : ℤ) ≤ W) (I : ℕ → Mem → Prop)
    (hI : ∀ k m v, I k m → I k (Function.update m rc v))
    (hbody : ∀ k, k < n → ∀ m, I k m → m rc = ((n - k : ℕ) : ℤ) → m r1 = 1 →
      RQ W B m (fun m' => I (k + 1) m' ∧ m' rc = m rc ∧ m' r1 = 1) T)
    {m₀ : Mem} (h0 : I 0 m₀) (hc : m₀ rc = n) (h1 : m₀ r1 = 1) :
    RQ W (forLoop rc r1 B) m₀ (fun m => I n m ∧ m rc = 0 ∧ m r1 = 1) (n * (T + 3) + 1) := by
  have := HT.for (B := B) (T := T) hrc hr1 hne n hn (fun _ k m => I k m) (fun _ k m v h => hI k m v h)
    (fun _ k hk => HT.ofRQ fun m ⟨hIk, hrc', hr1'⟩ => (hbody k hk m hIk hrc' hr1').mono
      (fun m' h => h) le_rfl)
  exact RQ.ofHT (P := fun m => I 0 m ∧ m rc = n ∧ m r1 = 1) this ⟨h0, hc, h1⟩

theorem RQ.while {W r : ℕ} (hr : r < 64) {B : Block} {T : ℕ} (n : ℕ)
    (Inv : Mem → Prop) (μ : Mem → ℕ)
    (hbody : ∀ m, Inv m → 0 < m r → RQ W B m (fun m' => Inv m' ∧ μ m' < μ m) T)
    {m₀ : Mem} (h0 : Inv m₀) (hμ : μ m₀ ≤ n) :
    RQ W (Block.while r B) m₀ (fun m => Inv m ∧ m r ≤ 0) (n * (T + 2) + 1) := by
  have := HT.while (B := B) (T := T) hr n (fun _ m => Inv m) (fun _ m => μ m)
    (fun _ => HT.ofRQ fun m ⟨hI, hp⟩ => hbody m hI hp)
  exact RQ.ofHT (P := fun m => Inv m ∧ μ m ≤ n) this ⟨h0, hμ⟩


theorem RQ.skip {W : ℕ} {m₀ : Mem} {Q : Mem → Prop} (h : Q m₀) (T : ℕ) : RQ W Block.skip m₀ Q T := by
  intro P b hP c hc ⟨hb, hm⟩
  obtain ⟨c', hc', hr, hcc⟩ := spec_skip blankTape P b hP c hc trivial
  subst hcc
  exact ⟨_, hc', hr, hb, hm ▸ h, by omega⟩

/-- The program of a closed block, run on an input, from an `RQ` triple on the initial memory. -/
theorem RQ.toProgram {W : ℕ} {B : Block} {input : List ℤ} {Q : Mem → Prop} {T : ℕ}
    (h : RQ W B (initMem input) Q T) (hb : Bnd W (initMem input)) :
    ∃ c', Q c'.mem ∧ Outputs B.toProgram blankTape input (outputOf c') ∧
      CostWithin B.toProgram blankTape input (T * κ W : ℕ) := by
  obtain ⟨c', _, ⟨_, hq, hc⟩, ho, hcw⟩ := spec_toProgram h input ⟨hb, rfl⟩
  refine ⟨c', hq, ho, hcw.mono ?_⟩
  simp only [initConfig] at hc
  exact_mod_cast (by omega : c'.cost ≤ T * κ W)

end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

theorem wl_of {W Γ : ℕ} (hΓ : wordLen (Γ : ℤ) ≤ W) {v : ℤ} (h : v.natAbs ≤ Γ) : wordLen v ≤ W :=
  le_trans (wordLen_mono (by simpa using h)) hΓ

/-- `y := x ^ e` by repeated multiplication; register `3` holds `1`, `e` is consumed. -/
def powB (y x e : ℕ) : Block :=
  (Block.straight [Instr.const y 1]).seq (forLoop e 3 (Block.straight [Instr.mul y y x]))

theorem noRand_powB (y x e : ℕ) : (powB y x e).NoRand :=
  (Block.noRand_straight (by simp)).seq (noRand_forLoop (Block.noRand_straight (by simp)))

theorem rq_pow {W Γ : ℕ} (hW : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {y x e : ℕ}
    (hy : y < 64) (hx : x < 64) (he : e < 64) (hyx : y ≠ x) (hye : y ≠ e) (hy3 : y ≠ 3)
    (hxe : x ≠ e) (he3 : e ≠ 3) (m : Mem) (E : ℕ) (hmE : m e = E) (hm3 : m 3 = 1)
    (hEΓ : E ≤ Γ) (hb : ∀ k ≤ E, (m x ^ k).natAbs ≤ Γ) :
    RQ W (powB y x e) m (fun m' => m' y = m x ^ E ∧ m' e = 0 ∧
      ∀ r, r ≠ y → r ≠ e → m' r = m r) (1 + (E * (1 + 3) + 1)) := by
  refine RQ.seq (Q₁ := fun m' => m' = Function.update m y 1) (RQ.str ?_ rfl (by simp)) ?_
  · simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨hy, by simp; omega⟩
  rintro m1 rfl
  refine (RQ.for (W := W) (by omega) (by norm_num) he3 E (wl_of hΓ (by simpa using hEΓ))
    (fun k m' => m' y = m x ^ k ∧ ∀ r, r ≠ y → r ≠ e → m' r = m r) ?_ ?_ ?_ ?_ ?_).mono ?_ le_rfl
  · rintro k m' v ⟨h1, h2⟩
    refine ⟨by rw [Function.update_of_ne hye]; exact h1, fun r hr1 hr2 => ?_⟩
    rw [Function.update_of_ne hr2]; exact h2 r hr1 hr2
  · rintro k hk m' ⟨h1, h2⟩ hc h3
    refine RQ.str ?_ ?_ (by simp)
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      refine ⟨hy, hy, hx, wl_of hΓ ?_⟩
      rw [h1, h2 x (Ne.symm hyx) hxe, ← pow_succ]; exact hb _ hk
    · simp only [mexecs_cons, mexecs_nil, mexec]
      refine ⟨⟨by rw [Function.update_self, h1, h2 x (Ne.symm hyx) hxe, pow_succ],
        fun r hr1 hr2 => by rw [Function.update_of_ne hr1]; exact h2 r hr1 hr2⟩, ?_, ?_⟩
      · rw [Function.update_of_ne (Ne.symm hye)]
      · rw [Function.update_of_ne (Ne.symm hy3)]; exact h3
  · exact ⟨by simp, fun r hr _ => by rw [Function.update_of_ne hr]⟩
  · rw [Function.update_of_ne (Ne.symm hye)]; exact hmE
  · rw [Function.update_of_ne (Ne.symm hy3)]; exact hm3
  · rintro m' ⟨⟨h1, h2⟩, h3, _⟩; exact ⟨h1, h3, h2⟩

end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

def body : Block :=
  (Block.straight [.mul 14 11 13, .add 14 14 10]).seq
  ((Block.ite 14 (Block.straight [.add 15 14 21, .const 16 0])
      (Block.straight [.const 15 0, .sub 16 21 14])).seq
  ((powB 17 25 16).seq ((powB 18 25 15).seq
  ((Block.straight [.mul 19 6 17, .mul 26 7 18, .sub 19 19 26, .add 19 19 3]).seq
   (Block.ite 19 (Block.straight [.add 12 12 3]) Block.skip)))))

theorem noRand_body : body.NoRand :=
  (Block.noRand_straight (by simp)).seq
  (((Block.noRand_straight (by simp)).ite (Block.noRand_straight (by simp))).seq
  ((noRand_powB _ _ _).seq ((noRand_powB _ _ _).seq
  ((Block.noRand_straight (by simp)).seq
   ((Block.noRand_straight (by simp)).ite Block.noRand_skip)))))

/-- Registers preserved by the loop body (except the counter `12`, tracked separately). -/
def BInv (U V C0 c12 : ℤ) (j : ℕ) (m : Mem) : Prop :=
  m 3 = 1 ∧ m 6 = U ∧ m 7 = V ∧ m 10 = C0 ∧ m 11 = c12 ∧ m 21 = 0 ∧ m 25 = 2 ∧ m 13 = j

theorem BInv.frame {U V C0 c12 : ℤ} {j : ℕ} {m m' : Mem} (h : BInv U V C0 c12 j m)
    (hf : ∀ r, r ∈ [3, 6, 7, 10, 11, 13, 21, 25] → m' r = m r) : BInv U V C0 c12 j m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hf _ (by simp)] <;> assumption

theorem rq_body {W Γ K : ℕ} (hW : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {U V C0 c12 : ℤ} {c j : ℕ}
    (m : Mem) (hI : BInv U V C0 c12 j m) (h12 : m 12 = c)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hA : (c12 * j + C0).natAbs ≤ K) (hcj : (c12 * j).natAbs ≤ Γ)
    (hK2 : 2 ^ K ≤ Γ) (hUV : (U + V) * 2 ^ K + 1 ≤ (Γ : ℤ)) (hc : c + 1 ≤ Γ) :
    RQ W body m (fun m' => BInv U V C0 c12 j m' ∧ m' 12 = c +
      (if V * 2 ^ (c12 * j + C0).toNat ≤ U * 2 ^ (-(c12 * j + C0)).toNat then 1 else 0))
      (2 + (3 + ((1 + (K * (1 + 3) + 1)) + ((1 + (K * (1 + 3) + 1)) + (4 + 2))))) := by
  set A := c12 * j + C0 with hAd
  have hI0 := hI
  obtain ⟨i3, i6, i7, i10, i11, i21, i25, i13⟩ := hI0
  have hKΓ : K ≤ Γ := le_trans (Nat.lt_two_pow_self).le hK2
  have hAΓ : A.natAbs ≤ Γ := le_trans hA hKΓ
  have p2 : ∀ k ≤ K, ((2 : ℤ) ^ k).natAbs ≤ Γ := fun k hk => by
    rw [Int.natAbs_pow]; simp only [Int.reduceAbs]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hk) hK2
  have e1K : A.toNat ≤ K := by omega
  have e2K : (-A).toNat ≤ K := by omega
  -- step 1
  refine RQ.seq (Q₁ := fun m1 => BInv U V C0 c12 j m1 ∧ m1 12 = c ∧ m1 14 = A) (RQ.str ?_ ?_ (by simp)) ?_
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp only [Function.update_apply]; norm_num
    rw [i11, i13, i10]
    exact ⟨wl_of hΓ hcj, wl_of hΓ hAΓ⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨hI.frame fun r hr => ?_, ?_, ?_⟩
    · simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Function.update_apply]
    · simp [Function.update_apply, h12]
    · simp [Function.update_apply, i11, i13, i10, hAd]
  rintro m1 ⟨hI1, h12', h14⟩
  have hI1' := hI1
  obtain ⟨j3, j6, j7, j10, j11, j21, j25, j13⟩ := hI1'
  -- step 2
  refine RQ.seq (Q₁ := fun m2 => BInv U V C0 c12 j m2 ∧ m2 12 = c ∧ m2 15 = A.toNat ∧
    m2 16 = (-A).toNat) (RQ.ite (by norm_num) (fun hpos => RQ.str ?_ ?_ (by simp))
      (fun hneg => RQ.str ?_ ?_ (by simp))) ?_
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp [Function.update_apply, h14, j21]
    exact ⟨wl_of hΓ hAΓ, by omega⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨hI1.frame fun r hr => ?_, ?_, ?_, ?_⟩
    · simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Function.update_apply]
    · simp [Function.update_apply, h12']
    · simp [Function.update_apply, h14, j21]; omega
    · simp [Function.update_apply]; omega
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp [Function.update_apply, h14, j21]
    exact ⟨by omega, wl_of hΓ (by simpa using hAΓ)⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨hI1.frame fun r hr => ?_, ?_, ?_, ?_⟩
    · simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Function.update_apply]
    · simp [Function.update_apply, h12']
    · simp [Function.update_apply]; omega
    · simp [Function.update_apply, h14, j21]; omega
  rintro m2 ⟨hI2, h12₂, h15, h16⟩
  have hI2' := hI2
  obtain ⟨k3, k6, k7, k10, k11, k21, k25, k13⟩ := hI2'
  -- step 3: 17 := 2 ^ e2
  refine RQ.seq (rq_pow (Γ := Γ) (y := 17) (x := 25) (e := 16) hW hΓ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m2 ((-A).toNat) h16 k3 (le_trans e2K hKΓ)
    (fun k hk => by rw [k25]; exact p2 k (le_trans hk e2K)) |>.mono (fun _ h => h)
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ e2K) _) _)) ?_
  rintro m3 ⟨h17, -, hf3⟩
  have hI3 := hI2.frame (m' := m3) fun r hr => by
    simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hf3 _ (by norm_num) (by norm_num)
  have h15₃ : m3 15 = A.toNat := by rw [hf3 _ (by norm_num) (by norm_num), h15]
  have h12₃ : m3 12 = c := by rw [hf3 _ (by norm_num) (by norm_num), h12₂]
  rw [k25] at h17
  -- step 4: 18 := 2 ^ e1
  refine RQ.seq (rq_pow (Γ := Γ) (y := 18) (x := 25) (e := 15) hW hΓ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m3 (A.toNat) h15₃ hI3.1 (le_trans e1K hKΓ)
    (fun k hk => by rw [hI3.2.2.2.2.2.2.1]; exact p2 k (le_trans hk e1K)) |>.mono (fun _ h => h)
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ e1K) _) _)) ?_
  rintro m4 ⟨h18, -, hf4⟩
  have hI4 := hI3.frame (m' := m4) fun r hr => by
    simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hf4 _ (by norm_num) (by norm_num)
  have h17₄ : m4 17 = 2 ^ (-A).toNat := by rw [hf4 _ (by norm_num) (by norm_num), h17]
  have h12₄ : m4 12 = c := by rw [hf4 _ (by norm_num) (by norm_num), h12₃]
  rw [hI3.2.2.2.2.2.2.1] at h18
  obtain ⟨l3, l6, l7, l10, l11, l21, l25, l13⟩ := hI4
  -- bounds
  have q1 : (0 : ℤ) ≤ 2 ^ (-A).toNat := by positivity
  have q2 : (0 : ℤ) ≤ 2 ^ A.toNat := by positivity
  have r1 : (2 : ℤ) ^ (-A).toNat ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) e2K
  have r2 : (2 : ℤ) ^ A.toNat ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) e1K
  have b1 : U * 2 ^ (-A).toNat ≤ U * 2 ^ K := mul_le_mul_of_nonneg_left r1 hU
  have b2 : V * 2 ^ A.toNat ≤ V * 2 ^ K := mul_le_mul_of_nonneg_left r2 hV
  have b3 : 0 ≤ U * 2 ^ (-A).toNat := mul_nonneg hU q1
  have b4 : 0 ≤ V * 2 ^ A.toNat := mul_nonneg hV q2
  have hUVK : (U + V) * 2 ^ K = U * 2 ^ K + V * 2 ^ K := add_mul _ _ _
  -- step 5
  refine RQ.seq (Q₁ := fun m5 => BInv U V C0 c12 j m5 ∧ m5 12 = c ∧
    m5 19 = U * 2 ^ (-A).toNat - V * 2 ^ A.toNat + 1) (RQ.str ?_ ?_ (by simp)) ?_
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp only [Function.update_apply]; norm_num
    rw [l6, h17₄, l7, h18, l3]
    refine ⟨wl_of hΓ ?_, wl_of hΓ ?_, wl_of hΓ ?_, wl_of hΓ ?_⟩ <;> omega
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨BInv.frame ⟨l3, l6, l7, l10, l11, l21, l25, l13⟩ fun r hr => ?_, ?_, ?_⟩
    · simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Function.update_apply]
    · simp [Function.update_apply, h12₄]
    · simp [Function.update_apply, l6, h17₄, l7, h18, l3]
  rintro m5 ⟨hI5, h12₅, h19⟩
  -- step 6
  refine RQ.ite (by norm_num) (fun hpos => RQ.str ?_ ?_ (by simp)) (fun hneg => RQ.skip ?_ _)
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    rw [h12₅, hI5.1]; exact ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by omega)⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨hI5.frame fun r hr => ?_, ?_⟩
    · simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Function.update_apply]
    · rw [Function.update_self, h12₅, hI5.1, if_pos (by omega)]
  · refine ⟨hI5, ?_⟩
    rw [h12₅, if_neg (by omega)]; simp
end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

def chunk1 (q : ℕ) : List Instr :=
  [.const 3 1, .const 20 3, .mul 4 2 20, .sub 5 1 4, .const 20 q, .mul 9 1 20]
def chunk2 (q : ℕ) (p : ℤ) : List Instr :=
  [.mul 7 7 8, .add 22 1 4, .mul 22 22 20, .const 23 (2 * p), .mul 24 23 5, .sub 10 24 22,
   .const 11 (12 * q), .const 12 0, .const 25 2, .const 21 0, .mul 13 1 1]

def pro (q : ℕ) (p : ℤ) : Block :=
  (Block.straight (chunk1 q)).seq ((powB 6 1 9).seq ((Block.straight [.mul 9 4 20]).seq
  ((powB 7 4 9).seq ((Block.straight [.mul 9 5 20]).seq ((powB 8 5 9).seq
  (Block.straight (chunk2 q p)))))))

def prog (q : ℕ) (p : ℤ) : Block :=
  (pro q p).seq ((forLoop 13 3 body).seq (Block.straight [.const 0 1, .add 1 12 12]))

theorem noRand_prog (q : ℕ) (p : ℤ) : (prog q p).NoRand :=
  ((Block.noRand_straight (by simp [chunk1])).seq ((noRand_powB _ _ _).seq
    ((Block.noRand_straight (by simp)).seq ((noRand_powB _ _ _).seq
    ((Block.noRand_straight (by simp)).seq ((noRand_powB _ _ _).seq
    (Block.noRand_straight (by simp [chunk2])))))))).seq
  ((noRand_forLoop noRand_body).seq (Block.noRand_straight (by simp)))

theorem nabs_of {v : ℤ} {G : ℕ} (h1 : -(G : ℤ) ≤ v) (h2 : v ≤ G) : v.natAbs ≤ G := by omega

def KK (n q : ℕ) (p : ℤ) : ℕ := 16 * (q + p.natAbs) * (n + 1) ^ 2
def GG (n q : ℕ) (p : ℤ) : ℕ := 4 * (n ^ (n * q) * 2 ^ KK n q p)
def WW (n q : ℕ) (p : ℤ) : ℕ := wordLen (GG n q p : ℤ) + 8

/-- The values of the registers after the prologue. -/
def ProPost (n w q : ℕ) (p : ℤ) (m : Mem) : Prop :=
  m 3 = 1 ∧ m 6 = (n : ℤ) ^ (n * q) ∧
  m 7 = ((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q) ∧
  m 10 = 2 * p * ((n - 3 * w : ℕ) : ℤ) - ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q ∧
  m 11 = 12 * q ∧ m 21 = 0 ∧ m 25 = 2 ∧ m 12 = 0 ∧ m 13 = ((n * n : ℕ) : ℤ)

theorem rq_pro (n w q : ℕ) (p : ℤ) (hn : 0 < n) (hw : 3 * w ≤ n) (hq : 0 < q) :
    RQ (WW n q p) (pro q p) (initMem [(n : ℤ), (w : ℤ)]) (ProPost n w q p)
      (6 + ((1 + (n * q * (1 + 3) + 1)) + (1 + ((1 + (3 * w * q * (1 + 3) + 1)) +
        (1 + ((1 + ((n - 3 * w) * q * (1 + 3) + 1)) + 11)))))) := by
  have hW : 8 ≤ WW n q p := by unfold WW; omega
  have hΓ : wordLen (GG n q p : ℤ) ≤ WW n q p := by unfold WW; omega
  set K := KK n q p with hKd
  set Γ := GG n q p with hΓd
  set W := WW n q p
  set P := p.natAbs with hPd
  have hqK : 16 * q * (n + 1) ^ 2 ≤ K := by rw [hKd, KK]; nlinarith
  have hPK : 16 * P * (n + 1) ^ 2 ≤ K := by rw [hKd, KK]; nlinarith
  have hN1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnN : n * n ≤ (n + 1) ^ 2 := by nlinarith
  have hU1 : 1 ≤ n ^ (n * q) := Nat.one_le_pow _ _ hn
  have h2K1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hKΓ : K ≤ Γ := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    rw [hΓd, GG]; nlinarith
  have hUΓ : n ^ (n * q) ≤ Γ := by rw [hΓd, GG]; nlinarith
  have hsm : ∀ x : ℕ, x ≤ 16 * q * (n + 1) ^ 2 → x ≤ Γ := fun x hx => by omega
  have hpw : ∀ x k E : ℕ, x ≤ n → k ≤ E → E ≤ n * q → (((x : ℤ)) ^ k).natAbs ≤ Γ := by
    intro x k E hx hk hE
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact le_trans (le_trans (Nat.pow_le_pow_left hx k) (Nat.pow_le_pow_right hn (hk.trans hE))) hUΓ
  have hnq : n * q ≤ 16 * q * (n + 1) ^ 2 := by nlinarith
  have s1 : n + 16 ≤ 16 * q * (n + 1) ^ 2 := by nlinarith
  have s0 : q ≤ 16 * q * (n + 1) ^ 2 := by nlinarith
  have wlN : ∀ x : ℕ, x ≤ Γ → wordLen (x : ℤ) ≤ W := fun x hx => wl_of hΓ (by simpa using hx)
  have hKe : K = 16 * (q * (n * n)) + 32 * (n * q) + 16 * q + 16 * (P * (n * n)) + 32 * (P * n)
      + 16 * P := by rw [hKd, KK]; ring
  have hnnq : n * n ≤ q * (n * n) := Nat.le_mul_of_pos_left _ hq
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have h3wq : (n + 3 * w) * q ≤ n * q + n * q := by
    rw [← add_mul]; exact Nat.mul_le_mul_right q (by omega)
  have F1 : 12 * q * (n * n) + 2 * P * n + 2 * (n * q) ≤ K := by
    rw [show 12 * q * (n * n) = 12 * (q * (n * n)) by ring, show 2 * P * n = 2 * (P * n) by ring]; omega
  have F2 : 12 * q ≤ K := by omega
  have F3 : 2 * (n * n) + 1 ≤ K := by omega
  have F4 : (n + 3 * w) * q ≤ K := by omega
  have F5 : 2 * P ≤ K := by omega
  have wlZ : ∀ x : ℕ, x ≤ Γ → ∀ v : ℤ, v = x → wordLen v ≤ W := fun x hx v hv => by
    rw [hv]; exact wlN x hx
  have i1 : initMem [(n : ℤ), (w : ℤ)] 1 = n := rfl
  have i2 : initMem [(n : ℤ), (w : ℤ)] 2 = w := rfl
  -- chunk 1
  refine RQ.seq (Q₁ := fun m => m 3 = 1 ∧ m 1 = n ∧ m 4 = ((3 * w : ℕ) : ℤ) ∧
    m 5 = ((n - 3 * w : ℕ) : ℤ) ∧ m 20 = q ∧ m 9 = ((n * q : ℕ) : ℤ)) (RQ.str ?_ ?_ (by simp [chunk1])) ?_
  · simp [chunk1, IOK, mexec, Function.update_apply, i1, i2]
    refine ⟨by omega, wlN 3 (by omega), ?_, ?_, wlN q (by omega), ?_⟩
    · rw [show (w : ℤ) * 3 = ((w * 3 : ℕ) : ℤ) by push_cast; ring]; exact wlN _ (by omega)
    · rw [show (n : ℤ) - w * 3 = ((n - 3 * w : ℕ) : ℤ) by omega]; exact wlN _ (by omega)
    · rw [show (n : ℤ) * q = ((n * q : ℕ) : ℤ) by push_cast; ring]; exact wlN _ (by omega)
  · simp [chunk1, mexec, Function.update_apply, i1, i2]
    exact ⟨by ring, by omega⟩
  rintro m1 ⟨a3, a1, a4, a5, a20, a9⟩
  -- U := n ^ (n q)
  refine RQ.seq (rq_pow (Γ := Γ) (y := 6) (x := 1) (e := 9) hW hΓ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m1 (n * q) a9 a3 (by omega)
    (fun k hk => by rw [a1]; exact hpw n k (n * q) le_rfl hk le_rfl)) ?_
  rintro m2 ⟨b6, -, f2⟩
  rw [a1] at b6
  have b3 : m2 3 = 1 := by rw [f2 _ (by norm_num) (by norm_num), a3]
  have b1 : m2 1 = n := by rw [f2 _ (by norm_num) (by norm_num), a1]
  have b4 : m2 4 = ((3 * w : ℕ) : ℤ) := by rw [f2 _ (by norm_num) (by norm_num), a4]
  have b5 : m2 5 = ((n - 3 * w : ℕ) : ℤ) := by rw [f2 _ (by norm_num) (by norm_num), a5]
  have b20 : m2 20 = q := by rw [f2 _ (by norm_num) (by norm_num), a20]
  have haq : 3 * w * q ≤ n * q := Nat.mul_le_mul_right _ hw
  have hbq : (n - 3 * w) * q ≤ n * q := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  -- 9 := a q
  refine RQ.seq (Q₁ := fun m => m = mexecs [.mul 9 4 20] m2) (RQ.str ?_ rfl (by simp)) ?_
  · simp [IOK, b4, b20]
    exact wlZ (3 * w * q) (by omega) _ (by push_cast; ring)
  rintro m3 rfl
  have c9 : mexecs [.mul 9 4 20] m2 9 = ((3 * w * q : ℕ) : ℤ) := by
    simp [mexec, b4, b20]
  have cf : ∀ r, r ≠ 9 → mexecs [.mul 9 4 20] m2 r = m2 r := fun r hr => by
    simp [mexec, Function.update_of_ne hr]
  refine RQ.seq (rq_pow (Γ := Γ) (y := 7) (x := 4) (e := 9) hW hΓ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (3 * w * q) c9
    (by rw [cf _ (by norm_num), b3]) (by omega)
    (fun k hk => by rw [cf _ (by norm_num), b4]; exact hpw _ k (3 * w * q) hw hk haq)) ?_
  rintro m4 ⟨d7, -, f4⟩
  rw [cf _ (by norm_num), b4] at d7
  have d3 : m4 3 = 1 := by rw [f4 _ (by norm_num) (by norm_num), cf _ (by norm_num), b3]
  have d1 : m4 1 = n := by rw [f4 _ (by norm_num) (by norm_num), cf _ (by norm_num), b1]
  have d4 : m4 4 = ((3 * w : ℕ) : ℤ) := by rw [f4 _ (by norm_num) (by norm_num), cf _ (by norm_num), b4]
  have d5 : m4 5 = ((n - 3 * w : ℕ) : ℤ) := by rw [f4 _ (by norm_num) (by norm_num), cf _ (by norm_num), b5]
  have d20 : m4 20 = q := by rw [f4 _ (by norm_num) (by norm_num), cf _ (by norm_num), b20]
  have d6 : m4 6 = (n : ℤ) ^ (n * q) := by rw [f4 _ (by norm_num) (by norm_num), cf _ (by norm_num), b6]
  -- 9 := b q
  refine RQ.seq (Q₁ := fun m => m = mexecs [.mul 9 5 20] m4) (RQ.str ?_ rfl (by simp)) ?_
  · simp [IOK, d5, d20]
    exact wlZ ((n - 3 * w) * q) (by omega) _ (by push_cast; ring)
  rintro m5 rfl
  have e9 : mexecs [.mul 9 5 20] m4 9 = (((n - 3 * w) * q : ℕ) : ℤ) := by
    simp [mexec, d5, d20]
  have ef : ∀ r, r ≠ 9 → mexecs [.mul 9 5 20] m4 r = m4 r := fun r hr => by
    simp [mexec, Function.update_of_ne hr]
  refine RQ.seq (rq_pow (Γ := Γ) (y := 8) (x := 5) (e := 9) hW hΓ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ ((n - 3 * w) * q) e9
    (by rw [ef _ (by norm_num), d3]) (by omega)
    (fun k hk => by rw [ef _ (by norm_num), d5]; exact hpw _ k _ (Nat.sub_le _ _) hk hbq)) ?_
  rintro m6 ⟨g8, -, f6⟩
  rw [ef _ (by norm_num), d5] at g8
  have g3 : m6 3 = 1 := by rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d3]
  have g1 : m6 1 = n := by rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d1]
  have g4 : m6 4 = ((3 * w : ℕ) : ℤ) := by rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d4]
  have g5 : m6 5 = ((n - 3 * w : ℕ) : ℤ) := by rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d5]
  have g20 : m6 20 = q := by rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d20]
  have g6 : m6 6 = (n : ℤ) ^ (n * q) := by rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d6]
  have g7 : m6 7 = ((3 * w : ℕ) : ℤ) ^ (3 * w * q) := by
    rw [f6 _ (by norm_num) (by norm_num), ef _ (by norm_num), d7]
  -- chunk 2
  have hV : ((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q) =
      (((3 * w) ^ (3 * w * q) * (n - 3 * w) ^ ((n - 3 * w) * q) : ℕ) : ℤ) := by push_cast; ring
  have hVle : (3 * w) ^ (3 * w * q) * (n - 3 * w) ^ ((n - 3 * w) * q) ≤ n ^ (n * q) := by
    calc (3 * w) ^ (3 * w * q) * (n - 3 * w) ^ ((n - 3 * w) * q)
        ≤ n ^ (3 * w * q) * n ^ ((n - 3 * w) * q) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = n ^ (n * q) := by rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hw]
  have hpP : -(P : ℤ) ≤ p ∧ p ≤ P := by omega
  have hbn : ((n - 3 * w : ℕ) : ℤ) ≤ n := by omega
  have hb0 : (0 : ℤ) ≤ ((n - 3 * w : ℕ) : ℤ) := by omega
  have hqK' : (16 * q * (n + 1) ^ 2 : ℤ) ≤ K := by exact_mod_cast hqK
  have hPK' : (16 * P * (n + 1) ^ 2 : ℤ) ≤ K := by exact_mod_cast hPK
  have hKΓ' : (K : ℤ) ≤ Γ := by exact_mod_cast hKΓ
  have hn0 : (0 : ℤ) ≤ n := by omega
  have hq0 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hP0 : (0 : ℤ) ≤ P := by omega
  have hab : ((3 * w : ℕ) : ℤ) ≤ n := by omega
  refine RQ.str ?_ ?_ (by simp [chunk2])
  · simp [chunk2, IOK, mexec, Function.update_apply, g1, g3, g4, g5, g6, g7, g8, g20]
    have hb2 : (2 * p * ((n - 3 * w : ℕ) : ℤ)).natAbs ≤ 2 * P * n := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hb3 : ((n + 3 * w : ℤ) * q).natAbs ≤ n * q + n * q := by
      rw [show ((n + 3 * w : ℤ) * q) = (((n + 3 * w) * q : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      exact h3wq
    refine ⟨wlZ _ (le_trans hVle hUΓ) _ (by push_cast; ring), wlZ (n + 3 * w) (by omega) _
      (by push_cast; ring), wlZ ((n + 3 * w) * q) (by omega) _ (by push_cast; ring),
      wl_of hΓ (by omega), wl_of hΓ (by omega), wl_of hΓ ?_, wlZ (12 * q) (by omega) _ (by push_cast; ring),
      by omega, wlN 2 (by omega), by omega, wlZ (n * n) (by omega) _ (by push_cast; ring)⟩
    exact le_trans (Int.natAbs_sub_le _ _) (le_trans (Nat.add_le_add hb2 hb3) (by omega))
  · simp [chunk2, ProPost, mexec, Function.update_apply, g1, g3, g4, g5, g6, g7, g8, g20]

end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

/-- The integer test for a candidate `j`. -/
def tst (U V C0 c12 : ℤ) (j : ℕ) : Prop :=
  V * 2 ^ (c12 * j + C0).toNat ≤ U * 2 ^ (-(c12 * j + C0)).toNat

instance (U V C0 c12 : ℤ) (j : ℕ) : Decidable (tst U V C0 c12 j) := by unfold tst; infer_instance

def cntS (U V C0 c12 : ℤ) (M k : ℕ) : ℕ := ((Finset.Ioc (M - k) M).filter (tst U V C0 c12)).card

theorem cntS_succ (U V C0 c12 : ℤ) (M k : ℕ) (hk : k < M) :
    cntS U V C0 c12 M (k + 1) = cntS U V C0 c12 M k + (if tst U V C0 c12 (M - k) then 1 else 0) := by
  unfold cntS
  have : Finset.Ioc (M - (k + 1)) M = insert (M - k) (Finset.Ioc (M - k) M) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; constructor <;> intro h <;> omega
  rw [this, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, Finset.mem_Ioc]; omega)]
  · rfl

theorem cntS_le (U V C0 c12 : ℤ) (M k : ℕ) : cntS U V C0 c12 M k ≤ k := by
  unfold cntS
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp; omega

def LI (U V C0 c12 : ℤ) (M : ℕ) (k : ℕ) (m : Mem) : Prop :=
  m 3 = 1 ∧ m 6 = U ∧ m 7 = V ∧ m 10 = C0 ∧ m 11 = c12 ∧ m 21 = 0 ∧ m 25 = 2 ∧
    m 12 = cntS U V C0 c12 M k

theorem rq_loop {W Γ K : ℕ} (hW : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {U V C0 c12 : ℤ} (M : ℕ)
    (m : Mem) (h0 : LI U V C0 c12 M 0 m) (h13 : m 13 = M) (hM : M ≤ Γ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hA : ∀ j ≤ M, (c12 * j + C0).natAbs ≤ K)
    (hcj : ∀ j ≤ M, (c12 * j).natAbs ≤ Γ)
    (hK2 : 2 ^ K ≤ Γ) (hUV : (U + V) * 2 ^ K + 1 ≤ (Γ : ℤ)) (hc : M + 1 ≤ Γ) :
    RQ W (forLoop 13 3 body) m (fun m' => LI U V C0 c12 M M m')
      (M * ((2 + (3 + ((1 + (K * (1 + 3) + 1)) + ((1 + (K * (1 + 3) + 1)) + (4 + 2))))) + 3) + 1) := by
  refine (RQ.for (W := W) (by norm_num) (by norm_num) (by norm_num) M
    (wl_of hΓ (by simpa using hM)) (LI U V C0 c12 M) ?_ ?_ h0 h13 h0.1).mono (fun m' h => h.1) le_rfl
  · rintro k m' v ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    simp only [LI, Function.update_apply]; norm_num
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  · rintro k hk m' ⟨a3, a6, a7, a10, a11, a21, a25, a12⟩ hrc h3
    have hj : M - k ≤ M := Nat.sub_le _ _
    refine (rq_body (K := K) hW hΓ (j := M - k) (c := cntS U V C0 c12 M k) m'
      ⟨a3, a6, a7, a10, a11, a21, a25, hrc⟩ a12 hU hV (hA _ hj) (hcj _ hj) hK2 hUV
      (by have := cntS_le U V C0 c12 M k; omega)).mono ?_ le_rfl
    rintro m'' ⟨⟨b3, b6, b7, b10, b11, b21, b25, b13⟩, b12⟩
    refine ⟨⟨b3, b6, b7, b10, b11, b21, b25, ?_⟩, by rw [b13, hrc], b3⟩
    rw [b12, cntS_succ _ _ _ _ _ _ hk]; unfold tst
    by_cases h : V * 2 ^ (c12 * ((M - k : ℕ) : ℤ) + C0).toNat ≤
        U * 2 ^ (-(c12 * ((M - k : ℕ) : ℤ) + C0)).toNat <;>
      simp only [h, if_true, if_false] <;> push_cast <;> ring

end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

theorem xlog2_div (a n : ℕ) (hn : 0 < n) :
    xlog2 ((a : ℝ) / n) = ((a : ℝ) * Real.logb 2 a - a * Real.logb 2 n) / n := by
  unfold xlog2
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [Real.logb_div (by positivity) (by positivity)]
    field_simp

theorem nh_eq (n a b : ℕ) (hn : 0 < n) (hab : a + b = n) :
    (n : ℝ) * binEntropy ((a : ℝ) / n) =
      n * Real.logb 2 n - a * Real.logb 2 a - b * Real.logb 2 b := by
  have h1 : (1 : ℝ) - a / n = (b : ℝ) / n := by
    have : (n : ℝ) = a + b := by exact_mod_cast hab.symm
    field_simp; linarith
  unfold binEntropy hgen
  rw [h1, xlog2_div a n hn, xlog2_div b n hn]
  have : xlog2 1 = 0 := by simp [xlog2]
  rw [this]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) = a + b := by exact_mod_cast hab.symm
  field_simp
  rw [this]; ring

/-- `logb 2` of a natural power. -/
theorem logb_natpow (x k : ℕ) : Real.logb 2 ((x ^ k : ℕ) : ℝ) = k * Real.logb 2 x := by
  push_cast; rw [Real.logb_pow]

theorem pow_pos' (x k : ℕ) (h : 0 < x ∨ k = 0) : 0 < x ^ k := by
  rcases h with h | rfl
  · exact pow_pos h k
  · simp

/-- The comparison underlying the split point. -/
theorem test_iff (n a b : ℕ) (hn : 0 < n) (hab : a + b = n) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (m : ℕ) :
    let δ : ℝ := (p : ℝ) / q
    let X : ℝ := (n : ℝ) / 6 * (1 + binEntropy ((a : ℝ) / n) + (a : ℝ) / n -
      2 * δ * (1 - (a : ℝ) / n)) / 2
    let A : ℤ := (q : ℤ) * (12 * m - n - a) + 2 * p * b
    let U : ℕ := n ^ (n * q)
    let V : ℕ := a ^ (a * q) * b ^ (b * q)
    ((m : ℝ) ≤ X ↔ (V : ℤ) * 2 ^ A.toNat ≤ (U : ℤ) * 2 ^ (-A).toNat) := by
  intro δ X A U V
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnab : (n : ℝ) = a + b := by exact_mod_cast hab.symm
  have hX : 12 * X = n + (n * Real.logb 2 n - a * Real.logb 2 a - b * Real.logb 2 b) + a
      - 2 * δ * b := by
    rw [← nh_eq n a b hn hab]
    simp only [X]
    field_simp
    rw [hnab]; ring
  have hU : 0 < U := pow_pos' _ _ (Or.inl hn)
  have hV : 0 < V := by
    apply Nat.mul_pos
    · rcases Nat.eq_zero_or_pos a with h | h
      · exact pow_pos' _ _ (Or.inr (by simp [h]))
      · exact pow_pos' _ _ (Or.inl h)
    · rcases Nat.eq_zero_or_pos b with h | h
      · exact pow_pos' _ _ (Or.inr (by simp [h]))
      · exact pow_pos' _ _ (Or.inl h)
  have hlogV : Real.logb 2 (V : ℝ) = (a * q : ℕ) * Real.logb 2 a + (b * q : ℕ) * Real.logb 2 b := by
    have h1 : (0 : ℝ) < ((a ^ (a * q) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pos_of_mul_pos_right hV)
    have h2 : (0 : ℝ) < ((b ^ (b * q) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pos_of_mul_pos_left hV)
    simp only [V]
    rw [Nat.cast_mul, Real.logb_mul h1.ne' h2.ne', logb_natpow, logb_natpow]
  have hlogU : Real.logb 2 (U : ℝ) = (n * q : ℕ) * Real.logb 2 n := logb_natpow _ _
  -- key real equivalence
  have key : (m : ℝ) ≤ X ↔ (A : ℝ) ≤ Real.logb 2 U - Real.logb 2 V := by
    rw [hlogU, hlogV]
    have hδ : δ * q = p := by simp only [δ]; field_simp
    simp only [A]; push_cast
    constructor
    · intro h
      have : 12 * (m : ℝ) ≤ 12 * X := by linarith
      rw [hX] at this
      have := mul_le_mul_of_nonneg_left this hqR.le
      nlinarith [hδ]
    · intro h
      have h12 : (q : ℝ) * (12 * m) ≤ q * (12 * X) := by rw [hX]; nlinarith [hδ]
      have := le_of_mul_le_mul_left h12 hqR
      linarith
  rw [key]
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  rw [le_sub_iff_add_le, ← Real.logb_rpow (b := 2) (x := (A : ℝ)) (by norm_num) (by norm_num),
    ← Real.logb_mul (by positivity) hVR.ne',
    Real.logb_le_logb (by norm_num) (by positivity) hUR]
  -- 2^A * V ≤ U  ↔  V 2^{A⁺} ≤ U 2^{A⁻}
  have hA : (A : ℝ) = (A.toNat : ℝ) - ((-A).toNat : ℝ) := by
    have : A = (A.toNat : ℤ) - ((-A).toNat : ℤ) := by omega
    exact_mod_cast this
  rw [hA, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  have hpos : (0 : ℝ) < 2 ^ (-A).toNat := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  constructor
  · intro h; exact_mod_cast (by linarith : (V : ℝ) * 2 ^ A.toNat ≤ U * 2 ^ (-A).toNat)
  · intro h
    have : ((V : ℤ) * 2 ^ A.toNat : ℝ) ≤ ((U : ℤ) * 2 ^ (-A).toNat : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

theorem count_floor (X : ℝ) (M : ℕ) :
    ((Finset.Ioc 0 M).filter (fun m : ℕ => (m : ℝ) ≤ X)).card = min ⌊X⌋₊ M := by
  have : (Finset.Ioc 0 M).filter (fun m : ℕ => (m : ℝ) ≤ X) = Finset.Ioc 0 (min ⌊X⌋₊ M) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h0, hM⟩, hX⟩
      exact ⟨h0, (Nat.le_floor_iff' (by omega)).2 hX, hM⟩
    · rintro ⟨h0, hX, hM⟩
      exact ⟨⟨h0, hM⟩, (Nat.le_floor_iff' (by omega)).1 hX⟩
  rw [this, Nat.card_Ioc]; omega

end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

theorem xlog2_nat_nonneg (a : ℕ) : 0 ≤ (a : ℝ) * Real.logb 2 a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast ha))

theorem logb_le_two_mul (n : ℕ) (hn : 0 < n) : Real.logb 2 n ≤ 2 * n := by
  have h1 : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hn)
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem X_le (n w : ℕ) (hn : 0 < n) (hw : 3 * w ≤ n) (δ : ℝ) (hδ1 : -(1 / 2) ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    (n : ℝ) / 6 * (1 + binEntropy (((3 * w : ℕ) : ℝ) / n) + ((3 * w : ℕ) : ℝ) / n -
      2 * δ * (1 - ((3 * w : ℕ) : ℝ) / n)) / 2 ≤ ((n * n : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hab : 3 * w + (n - 3 * w) = n := by omega
  have hnh := nh_eq n (3 * w) (n - 3 * w) hn hab
  have ha := xlog2_nat_nonneg (3 * w)
  have hb := xlog2_nat_nonneg (n - 3 * w)
  have hl := logb_le_two_mul n hn
  have hwR : ((3 * w : ℕ) : ℝ) ≤ n := by exact_mod_cast hw
  have hw0 : (0 : ℝ) ≤ ((3 * w : ℕ) : ℝ) := by positivity
  have key : (n : ℝ) / 6 * (1 + binEntropy (((3 * w : ℕ) : ℝ) / n) + ((3 * w : ℕ) : ℝ) / n -
      2 * δ * (1 - ((3 * w : ℕ) : ℝ) / n)) / 2 = ((n : ℝ) + n * binEntropy (((3 * w : ℕ) : ℝ) / n)
        + ((3 * w : ℕ) : ℝ) - 2 * δ * (n - ((3 * w : ℕ) : ℝ))) / 12 := by
    field_simp; ring
  rw [key, hnh]
  push_cast
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : -(2 * δ * ((n : ℝ) - 3 * w)) ≤ (n : ℝ) - 3 * w := by
    have : (0 : ℝ) ≤ (n : ℝ) - 3 * w := by push_cast at hwR; linarith
    nlinarith
  push_cast at ha hb hwR hw0
  rw [div_le_iff₀ (by norm_num)]
  nlinarith


theorem rq_prog (n w q : ℕ) (p : ℤ) (hn : 0 < n) (hw : 3 * w ≤ n) (hq : 0 < q) :
    RQ (WW n q p) (prog q p) (initMem [(n : ℤ), (w : ℤ)])
      (fun m => m 0 = 1 ∧ m 1 = 2 * (cntS ((n : ℤ) ^ (n * q))
        (((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q))
        (2 * p * ((n - 3 * w : ℕ) : ℤ) - ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q) (12 * q) (n * n) (n * n) : ℤ))
      ((6 + ((1 + (n * q * (1 + 3) + 1)) + (1 + ((1 + (3 * w * q * (1 + 3) + 1)) +
        (1 + ((1 + ((n - 3 * w) * q * (1 + 3) + 1)) + 11)))))) +
       ((n * n * ((2 + (3 + ((1 + (KK n q p * (1 + 3) + 1)) + ((1 + (KK n q p * (1 + 3) + 1)) +
         (4 + 2))))) + 3) + 1) + 2)) := by
  have hW : 8 ≤ WW n q p := by unfold WW; omega
  have hΓ : wordLen (GG n q p : ℤ) ≤ WW n q p := by unfold WW; omega
  set K := KK n q p with hKd
  set Γ := GG n q p with hΓd
  set W := WW n q p
  set P := p.natAbs with hPd
  have hU1 : 1 ≤ n ^ (n * q) := Nat.one_le_pow _ _ hn
  have h2K1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hKΓ : K ≤ Γ := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    rw [hΓd, GG]; nlinarith
  have hK2 : 2 ^ K ≤ Γ := by rw [hΓd, GG]; nlinarith
  have hKe : K = 16 * (q * (n * n)) + 32 * (n * q) + 16 * q + 16 * (P * (n * n)) + 32 * (P * n)
      + 16 * P := by rw [hKd, KK]; ring
  have hnnq : n * n ≤ q * (n * n) := Nat.le_mul_of_pos_left _ hq
  have h3wq : (n + 3 * w) * q ≤ n * q + n * q := by
    rw [← add_mul]; exact Nat.mul_le_mul_right q (by omega)
  have F1 : 12 * q * (n * n) + 2 * P * n + 2 * (n * q) ≤ K := by
    rw [show 12 * q * (n * n) = 12 * (q * (n * n)) by ring, show 2 * P * n = 2 * (P * n) by ring]; omega
  have F3 : 2 * (n * n) + 1 ≤ K := by omega
  have hVle : (3 * w) ^ (3 * w * q) * (n - 3 * w) ^ ((n - 3 * w) * q) ≤ n ^ (n * q) := by
    calc (3 * w) ^ (3 * w * q) * (n - 3 * w) ^ ((n - 3 * w) * q)
        ≤ n ^ (3 * w * q) * n ^ ((n - 3 * w) * q) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = n ^ (n * q) := by rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hw]
  have hUV : ((n : ℤ) ^ (n * q) + ((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q))
      * 2 ^ K + 1 ≤ (Γ : ℤ) := by
    have e : ((n : ℤ) ^ (n * q) + ((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q))
      * 2 ^ K + 1 = ((((n ^ (n * q) + (3 * w) ^ (3 * w * q) * (n - 3 * w) ^ ((n - 3 * w) * q)) * 2 ^ K
        + 1 : ℕ)) : ℤ) := by push_cast; ring
    rw [e]; norm_cast; rw [hΓd, GG]; nlinarith
  have hb2 : (2 * p * ((n - 3 * w : ℕ) : ℤ)).natAbs ≤ 2 * P * n := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hb3 : ((n + ((3 * w : ℕ) : ℤ)) * q).natAbs ≤ n * q + n * q := by
    rw [show ((n + ((3 * w : ℕ) : ℤ)) * q) = (((n + 3 * w) * q : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
    exact h3wq
  have hC0 : (2 * p * ((n - 3 * w : ℕ) : ℤ) - ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q).natAbs ≤
      2 * P * n + (n * q + n * q) := le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add hb2 hb3)
  have hcj : ∀ j ≤ n * n, ((12 * q : ℤ) * (j : ℤ)).natAbs ≤ 12 * q * (n * n) := fun j hj => by
    rw [show ((12 * q : ℤ) * (j : ℤ)) = ((12 * q * j : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hj
  refine RQ.seq (rq_pro n w q p hn hw hq) fun m1 hP => ?_
  obtain ⟨a3, a6, a7, a10, a11, a21, a25, a12, a13⟩ := hP
  refine RQ.seq (rq_loop (K := K) hW hΓ (n * n) m1
    ⟨a3, a6, a7, a10, a11, a21, a25, by rw [a12]; simp [cntS]⟩ a13 (by omega)
    (by positivity) (by positivity)
    (fun j hj => le_trans (Int.natAbs_add_le _ _) (by have := hcj j hj; omega))
    (fun j hj => by have := hcj j hj; omega) hK2 hUV (by omega)) fun m2 hL => ?_
  obtain ⟨b3, -, -, -, -, -, -, b12⟩ := hL
  have hcnt := cntS_le ((n : ℤ) ^ (n * q))
        (((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q))
        (2 * p * ((n - 3 * w : ℕ) : ℤ) - ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q) (12 * q) (n * n) (n * n)
  refine RQ.str ?_ ?_ (by simp)
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    rw [Function.update_of_ne (by norm_num : (12 : ℕ) ≠ 0), b12]
    refine ⟨⟨by norm_num, by simp; omega⟩, by norm_num, by norm_num, by norm_num, wl_of hΓ (by omega)⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨by simp [Function.update_apply], ?_⟩
    rw [Function.update_self, Function.update_of_ne (by norm_num : (12 : ℕ) ≠ 0), b12]; ring

end SubsetSumPartialMatch.SubsetSum.SPLIT

namespace SubsetSumPartialMatch.SubsetSum.SPLIT
open SubsetSumPartialMatch.SubsetSum

theorem cost_bound (n w q : ℕ) (p : ℤ) (hn : 0 < n) (hw : 3 * w ≤ n) (hq : 0 < q) :
    ((6 + ((1 + (n * q * (1 + 3) + 1)) + (1 + ((1 + (3 * w * q * (1 + 3) + 1)) +
        (1 + ((1 + ((n - 3 * w) * q * (1 + 3) + 1)) + 11)))))) +
       ((n * n * ((2 + (3 + ((1 + (KK n q p * (1 + 3) + 1)) + ((1 + (KK n q p * (1 + 3) + 1)) +
         (4 + 2))))) + 3) + 1) + 2)) * κ (WW n q p) ≤
      (71 * (16 * (q + p.natAbs)) * (14 + q + 16 * (q + p.natAbs)) ^ 2) * (n + 1) ^ 8 := by
  set c1 := 16 * (q + p.natAbs) with hc1
  set N2 := (n + 1) ^ 2 with hN2
  have hK : KK n q p = c1 * N2 := by rw [KK, hc1, hN2]
  have hc16 : 16 ≤ c1 := by rw [hc1]; omega
  have hqc : q ≤ c1 := by rw [hc1]; omega
  have hN1 : 1 ≤ N2 := Nat.one_le_pow _ _ (by omega)
  have hnn : n * n ≤ N2 := by rw [hN2]; nlinarith
  have hnN : n ≤ N2 := by rw [hN2]; nlinarith
  have hnq : n * q ≤ c1 * N2 := by
    calc n * q ≤ N2 * q := Nat.mul_le_mul_right _ hnN
      _ ≤ N2 * c1 := Nat.mul_le_mul_left _ hqc
      _ = c1 * N2 := mul_comm _ _
  have h3 : 3 * w * q ≤ c1 * N2 := le_trans (Nat.mul_le_mul_right _ hw) hnq
  have h4 : (n - 3 * w) * q ≤ c1 * N2 := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hnq
  -- the instruction count
  have hT : ((6 + ((1 + (n * q * (1 + 3) + 1)) + (1 + ((1 + (3 * w * q * (1 + 3) + 1)) +
        (1 + ((1 + ((n - 3 * w) * q * (1 + 3) + 1)) + 11)))))) +
       ((n * n * ((2 + (3 + ((1 + (KK n q p * (1 + 3) + 1)) + ((1 + (KK n q p * (1 + 3) + 1)) +
         (4 + 2))))) + 3) + 1) + 2)) ≤ 71 * c1 * N2 ^ 2 := by
    rw [hK]
    have e1 : n * n * (8 * (c1 * N2) + 18) ≤ N2 * (8 * (c1 * N2) + 18) := Nat.mul_le_mul_right _ hnn
    have e2 : c1 * N2 ≤ c1 * N2 ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    have e3 : N2 ≤ N2 ^ 2 := by nlinarith
    have e4 : 1 ≤ N2 ^ 2 := by nlinarith
    have e5 : N2 * (8 * (c1 * N2) + 18) = 8 * (c1 * N2 ^ 2) + 18 * N2 := by ring
    have e6 : 71 * c1 * N2 ^ 2 = 71 * (c1 * N2 ^ 2) := by ring
    have e7 : 16 * N2 ^ 2 ≤ c1 * N2 ^ 2 := Nat.mul_le_mul_right _ hc16
    have e8 : n * n * ((2 + (3 + ((1 + (c1 * N2 * (1 + 3) + 1)) + ((1 + (c1 * N2 * (1 + 3) + 1)) +
         (4 + 2))))) + 3) = n * n * (8 * (c1 * N2) + 18) := by ring
    rw [e8]; omega
  -- the word length
  have hG : GG n q p < 2 ^ (3 + n * (n * q) + KK n q p) := by
    have h1 : n ^ (n * q) ≤ 2 ^ (n * (n * q)) := by
      calc n ^ (n * q) ≤ (2 ^ n) ^ (n * q) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ (n * (n * q)) := (pow_mul _ _ _).symm
    rw [GG, pow_add, pow_add]
    calc 4 * (n ^ (n * q) * 2 ^ KK n q p) ≤ 4 * (2 ^ (n * (n * q)) * 2 ^ KK n q p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ < 2 ^ 3 * 2 ^ (n * (n * q)) * 2 ^ KK n q p := by
          have hz : 0 < 2 ^ (n * (n * q)) * 2 ^ KK n q p := by positivity
          rw [mul_assoc]; nlinarith
  have hWl : WW n q p ≤ (12 + q + c1) * N2 := by
    have := wordLen_le_of_lt_two_pow (v := (GG n q p : ℤ)) (m := 3 + n * (n * q) + KK n q p)
      (by simpa using hG)
    have e : n * (n * q) = q * (n * n) := by ring
    have e2 : q * (n * n) ≤ q * N2 := Nat.mul_le_mul_left _ hnn
    rw [WW, hK] at *
    rw [e] at this
    have : (12 + q + c1) * N2 = 12 * N2 + q * N2 + c1 * N2 := by ring
    omega
  have hκ : κ (WW n q p) ≤ (14 + q + c1) ^ 2 * N2 ^ 2 := by
    unfold κ
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) 2
  calc _ ≤ (71 * c1 * N2 ^ 2) * ((14 + q + c1) ^ 2 * N2 ^ 2) := Nat.mul_le_mul hT hκ
    _ = (71 * c1 * (14 + q + c1) ^ 2) * (n + 1) ^ 8 := by rw [hN2]; ring

end SubsetSumPartialMatch.SubsetSum.SPLIT

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.SPLIT

theorem solution (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) :
    ∃ P : Program, Deterministic P ∧ ∃ (C : ℝ) (k : ℕ),
      ∀ n w : ℕ, 6 ∣ n → 0 < n → w ≤ n / 6 →
        Outputs P blankTape [(n : ℤ), (w : ℤ)]
            [((splitPoint n (l : ℝ) (r : ℝ) (density n w) : ℕ) : ℤ)] ∧
          CostWithin P blankTape [(n : ℤ), (w : ℤ)] (C * ((n : ℝ) + 1) ^ k) := by
  set p := (l - r).num with hpd
  set q := (l - r).den with hqd
  have hq : 0 < q := (l - r).den_pos
  refine ⟨(prog q p).toProgram, (noRand_prog q p).toProgram,
    ((71 * (16 * (q + p.natAbs)) * (14 + q + 16 * (q + p.natAbs)) ^ 2 : ℕ) : ℝ), 8,
    fun n w _ hn hw => ?_⟩
  have hw3 : 3 * w ≤ n := by omega
  -- the bound on the initial memory
  have hb : Bnd (WW n q p) (initMem [(n : ℤ), (w : ℤ)]) := by
    have hΓ : wordLen (GG n q p : ℤ) ≤ WW n q p := by unfold WW; omega
    have hnΓ : n + 2 ≤ GG n q p := by
      have h1 : KK n q p < 2 ^ KK n q p := Nat.lt_two_pow_self
      have h2 : n + 2 ≤ KK n q p := by
        unfold KK
        have : n + 2 ≤ 16 * (n + 1) ^ 2 := by nlinarith
        calc n + 2 ≤ 16 * (n + 1) ^ 2 := this
          _ ≤ 16 * (q + p.natAbs) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 1 ≤ n ^ (n * q) := Nat.one_le_pow _ _ hn
      unfold GG; nlinarith
    refine ⟨by unfold WW; omega, fun a => ?_⟩
    rcases a with _ | _ | _ | a
    · exact wl_of hΓ (by simp [initMem]; omega)
    · exact wl_of hΓ (by simp [initMem]; omega)
    · exact wl_of hΓ (by simp [initMem]; omega)
    · exact wl_of hΓ (by simp [initMem])
  obtain ⟨c', ⟨h0, h1⟩, ho, hc⟩ := (rq_prog n w q p hn hw3 hq).toProgram hb
  refine ⟨?_, hc.mono ?_⟩
  · have hout : outputOf c' = [c'.mem 1] := by
      unfold outputOf; rw [h0]; simp
    rw [hout] at ho
    convert ho using 3
    rw [h1]
    -- identify the count with the floor
    set X : ℝ := (n : ℝ) / 6 * (1 + binEntropy (((3 * w : ℕ) : ℝ) / n) + ((3 * w : ℕ) : ℝ) / n -
      2 * ((p : ℝ) / q) * (1 - ((3 * w : ℕ) : ℝ) / n)) / 2 with hX
    have hδ : ((l : ℝ) - (r : ℝ)) = (p : ℝ) / q := by
      rw [← Rat.cast_sub, Rat.cast_def]
    have hsp : splitPoint n (l : ℝ) (r : ℝ) (density n w) = 2 * ⌊X⌋₊ := by
      unfold splitPoint density
      rw [hδ, hX]; push_cast; ring_nf
    have hcnt : cntS ((n : ℤ) ^ (n * q))
        (((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q))
        (2 * p * ((n - 3 * w : ℕ) : ℤ) - ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q) (12 * q) (n * n) (n * n)
        = ⌊X⌋₊ := by
      unfold cntS
      rw [Nat.sub_self]
      have hf : (Finset.Ioc 0 (n * n)).filter (tst ((n : ℤ) ^ (n * q))
          (((3 * w : ℕ) : ℤ) ^ (3 * w * q) * ((n - 3 * w : ℕ) : ℤ) ^ ((n - 3 * w) * q))
          (2 * p * ((n - 3 * w : ℕ) : ℤ) - ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q) (12 * q)) =
          (Finset.Ioc 0 (n * n)).filter (fun j : ℕ => (j : ℝ) ≤ X) := by
        refine Finset.filter_congr fun j _ => ?_
        have := test_iff n (3 * w) (n - 3 * w) hn (by omega) p q hq j
        simp only at this
        rw [hX, this]
        unfold tst
        have eA : (12 * (q : ℤ)) * (j : ℤ) + (2 * p * ((n - 3 * w : ℕ) : ℤ) -
            ((n : ℤ) + ((3 * w : ℕ) : ℤ)) * q) =
            (q : ℤ) * (12 * j - n - ((3 * w : ℕ) : ℤ)) + 2 * p * ((n - 3 * w : ℕ) : ℤ) := by ring
        rw [eA]; push_cast; exact Iff.rfl
      rw [hf, count_floor]
      have hle := X_le n w hn hw3 ((p : ℝ) / q) (by
        rw [← hδ]; have : -(1 / 2 : ℚ) ≤ l - r := by linarith
        have h := (Rat.cast_le (K := ℝ)).mpr this; push_cast at h ⊢; linarith) (by
        rw [← hδ]; have : l - r ≤ 1 / 2 := by linarith
        have h := (Rat.cast_le (K := ℝ)).mpr this; push_cast at h ⊢; linarith)
      exact min_eq_left (Nat.floor_le_of_le (by rw [hX]; exact hle))
    rw [hcnt, hsp]; push_cast; ring
  · have := cost_bound n w q p hn hw3 hq
    refine le_trans (Nat.cast_le (α := ℝ).mpr this) (le_of_eq ?_)
    push_cast; ring
