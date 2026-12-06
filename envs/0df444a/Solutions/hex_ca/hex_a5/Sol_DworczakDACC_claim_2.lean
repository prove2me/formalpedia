-- Prove2me | solution 1 for DworczakDACC.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:03:41.60114+00:00
-- url     : https://prove2.me/submissions/4b920eb2-8958-400e-aced-13ff97bdfa5a

import Mathlib
import Definitions.hex_c6.hex_cd.Def_RuralHospitals_Market
import Definitions.hex_89.hex_77.Def_DworczakDACC_State
import Definitions.hex_5f.hex_65.Def_DworczakDACC_Stopped
import Definitions.hex_c4.hex_97.Def_DworczakDACC_run

set_option linter.unusedSectionVars false

namespace DworczakDACC.BudgetInv

open RuralHospitals DworczakDACC

variable {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

def Inv (s : State D H) : Prop :=
  ∀ d h, (h ∈ s.budM d ∨ d ∈ s.budW h) ∧ (s.mateM d = some h → h ∈ s.budM d ∧ d ∈ s.budW h) ∧
    (s.mateM d = some h ↔ s.mateW h = some d)

lemma bestM_mem (Mk : Market D H) (d : D) (B : Finset H) (h : H) (hb : bestM Mk d B = some h) :
    h ∈ B := by
  unfold bestM at hb
  have := Finset.choose_mem _ _ (by
      obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (insert none (B.image some)) (Mk.docRank d)
        ⟨none, Finset.mem_insert_self _ _⟩
      refine ⟨o, ⟨ho, hmin⟩, ?_⟩
      rintro o' ⟨ho', hmin'⟩
      exact Mk.docRank_injective d (le_antisymm (hmin' o ho) (hmin o' ho')))
  rw [hb] at this
  simpa using this

lemma bestW_mem (Mk : Market D H) (h : H) (B : Finset D) (d : D) (hb : bestW Mk h B = some d) :
    d ∈ B := by
  unfold bestW at hb
  have := Finset.choose_mem _ _ (by
      obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (insert none (B.image some)) (Mk.hospRank h)
        ⟨none, Finset.mem_insert_self _ _⟩
      refine ⟨o, ⟨ho, hmin⟩, ?_⟩
      rintro o' ⟨ho', hmin'⟩
      exact Mk.hospRank_injective h (le_antisymm (hmin' o ho) (hmin o' ho')))
  rw [hb] at this
  simpa using this

lemma inv_init : Inv (State.init D H) := by
  intro d h; simp [State.init]

/-- Unmatch `d`–`h`, erasing `d` from `B_h`. -/
lemma inv_unmatchW (t : State D H) (d : D) (h : H) (hI : Inv t) (hm : t.mateM d = some h) :
    Inv { t with budW := Function.update t.budW h ((t.budW h).erase d)
                 mateM := Function.update t.mateM d none
                 mateW := Function.update t.mateW h none } := by
  intro x y
  have hh := (hI d h).2.1 hm
  have hw : t.mateW h = some d := ((hI d h).2.2).1 hm
  obtain ⟨h1, h2, h3⟩ := hI x y
  simp only [Function.update_apply]
  by_cases hx : x = d <;> by_cases hy : y = h <;> subst_vars <;> simp_all
  all_goals grind

/-- Unmatch `d`–`h`, erasing `h` from `B_d`. -/
lemma inv_unmatchM (t : State D H) (d : D) (h : H) (hI : Inv t) (hm : t.mateW h = some d) :
    Inv { t with budM := Function.update t.budM d ((t.budM d).erase h)
                 mateM := Function.update t.mateM d none
                 mateW := Function.update t.mateW h none } := by
  intro x y
  have hm' : t.mateM d = some h := ((hI d h).2.2).2 hm
  have hh := (hI d h).2.1 hm'
  obtain ⟨h1, h2, h3⟩ := hI x y
  simp only [Function.update_apply]
  by_cases hx : x = d <;> by_cases hy : y = h <;> subst_vars <;> simp_all
  all_goals grind

def bA (d : D) (t : State D H) : State D H × List (D ⊕ H) :=
  match t.mateM d with
  | none => (t, [])
  | some h' =>
    ({ t with
        budW := Function.update t.budW h' ((t.budW h').erase d)
        mateM := Function.update t.mateM d none
        mateW := Function.update t.mateW h' none },
      if d ∈ t.appW h' then [Sum.inr h'] else [])

def bB (h : H) (t : State D H) : State D H × List (D ⊕ H) :=
  match t.mateW h with
  | none => (t, [])
  | some d' =>
    ({ t with
        budM := Function.update t.budM d' ((t.budM d').erase h)
        mateM := Function.update t.mateM d' none
        mateW := Function.update t.mateW h none },
      if h ∈ t.appM d' then [Sum.inl d'] else [])

def Pre (d : D) (h : H) (t : State D H) : Prop :=
  Inv t ∧ h ∈ t.budM d ∧ d ∈ t.budW h ∧ t.mateM d ≠ some h

lemma bA_pre (d : D) (h : H) (t : State D H) (hp : Pre d h t) :
    Pre d h (bA d t).1 ∧ (bA d t).1.mateM d = none ∧ (bA d t).1.mateW h = t.mateW h := by
  obtain ⟨hI, h1, h2, h3⟩ := hp
  unfold bA
  split
  · exact ⟨⟨hI, h1, h2, h3⟩, by assumption, rfl⟩
  rename_i h' hm
  have hne : h' ≠ h := by rintro rfl; exact h3 hm
  refine ⟨⟨inv_unmatchW t d h' hI hm, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Function.update_apply, hne.symm, h1, h2]

lemma bB_pre (d : D) (h : H) (t : State D H) (hp : Pre d h t) :
    Pre d h (bB h t).1 ∧ (bB h t).1.mateW h = none ∧ (bB h t).1.mateM d = t.mateM d := by
  obtain ⟨hI, h1, h2, h3⟩ := hp
  unfold bB
  split
  · exact ⟨⟨hI, h1, h2, h3⟩, by assumption, rfl⟩
  rename_i d' hm
  have hne : d' ≠ d := by
    rintro rfl; exact h3 (((hI d' h).2.2).2 hm)
  refine ⟨⟨inv_unmatchM t d' h hI hm, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Function.update_apply, hne.symm, h1, h2, h3]

lemma inv_match (d : D) (h : H) (t : State D H) (hp : Pre d h t) (hd : t.mateM d = none)
    (hh : t.mateW h = none) :
    Inv { t with mateM := Function.update t.mateM d (some h)
                 mateW := Function.update t.mateW h (some d) } := by
  obtain ⟨hI, h1, h2, -⟩ := hp
  intro x y
  obtain ⟨g1, g2, g3⟩ := hI x y
  have k1 := (hI d y).2.2
  have k2 := (hI x h).2.2
  simp only [Function.update_apply]
  by_cases hx : x = d <;> by_cases hy : y = h <;> subst_vars <;> simp_all
  all_goals grind

lemma inv_blocks (d : D) (h : H) (t : State D H) (hp : Pre d h t) (ab : Bool) :
    Inv (let r₁ := if ab then bA d t else bB h t
         let r₂ := if ab then bB h r₁.1 else bA d r₁.1
         ({ r₂.1 with
            mateM := Function.update r₂.1.mateM d (some h)
            mateW := Function.update r₂.1.mateW h (some d) }, r₂.2 ++ r₁.2)).1 := by
  cases ab
  · obtain ⟨p1, e1, -⟩ := bB_pre d h t hp
    obtain ⟨p2, e2, e3⟩ := bA_pre d h _ p1
    exact inv_match d h _ p2 e2 (e3.trans e1)
  · obtain ⟨p1, e1, -⟩ := bA_pre d h t hp
    obtain ⟨p2, e2, e3⟩ := bB_pre d h _ p1
    exact inv_match d h _ p2 (e3.trans e1) e2

lemma inv_applies_inl (Mk : Market D H) (ab : Bool) (d : D) (s : State D H) (hI : Inv s) :
    Inv (applies Mk ab (Sum.inl d) s).1 := by
  rcases hb : bestM Mk d (s.budM d) with _ | h0
  · simp only [applies, hb]; exact hI
  have hmem := bestM_mem Mk d _ h0 hb
  by_cases hne : s.mateM d = some h0
  · simp only [applies, hb, hne, if_true]; exact hI
  by_cases hacc : Mk.hospRank h0 (some d) < Mk.hospRank h0 (s.mateW h0)
  · have key := inv_blocks d h0
      { s with
          appW := Function.update s.appW h0 (insert d (s.appW h0))
          budW := Function.update s.budW h0 (insert d (s.budW h0)) }
      ⟨fun x y => ?_, hmem, by simp, hne⟩ ab
    · simp only [applies, hb, hne, if_false]
      rw [if_pos hacc]
      exact key
    · obtain ⟨g1, g2, g3⟩ := hI x y
      refine ⟨?_, ?_, g3⟩
      · rcases g1 with g | g
        · exact Or.inl g
        · right; simp only [Function.update_apply]; split_ifs <;> simp_all
      · intro hm; obtain ⟨a, b⟩ := g2 hm
        refine ⟨a, ?_⟩; simp only [Function.update_apply]; split_ifs <;> simp_all
  · simp only [applies, hb, hne, if_false]
    rw [if_neg hacc]
    intro x y
    obtain ⟨g1, g2, g3⟩ := hI x y
    dsimp only
    refine ⟨?_, ?_, g3⟩ <;> simp only [Function.update_apply] <;> grind

lemma inv_applies_inr (Mk : Market D H) (ab : Bool) (h : H) (s : State D H) (hI : Inv s) :
    Inv (applies Mk ab (Sum.inr h) s).1 := by
  rcases hb : bestW Mk h (s.budW h) with _ | d0
  · simp only [applies, hb]; exact hI
  have hmem := bestW_mem Mk h _ d0 hb
  by_cases hne : s.mateW h = some d0
  · simp only [applies, hb, hne, if_true]; exact hI
  have hne' : s.mateM d0 ≠ some h := fun e => hne (((hI d0 h).2.2).1 e)
  by_cases hacc : Mk.docRank d0 (some h) < Mk.docRank d0 (s.mateM d0)
  · have hp : Pre d0 h
        { s with
            appM := Function.update s.appM d0 (insert h (s.appM d0))
            budM := Function.update s.budM d0 (insert h (s.budM d0)) } := by
      refine ⟨fun x y => ?_, by simp, hmem, hne'⟩
      obtain ⟨g1, g2, g3⟩ := hI x y
      refine ⟨?_, ?_, g3⟩
      · rcases g1 with g | g
        · left; simp only [Function.update_apply]; split_ifs <;> simp_all
        · exact Or.inr g
      · intro hm; obtain ⟨a, b⟩ := g2 hm
        refine ⟨?_, b⟩; simp only [Function.update_apply]; split_ifs <;> simp_all
    simp only [applies, hb, hne, if_false]
    rw [if_pos hacc]
    cases ab
    · exact inv_blocks d0 h _ hp true
    · exact inv_blocks d0 h _ hp false
  · simp only [applies, hb, hne, if_false]
    rw [if_neg hacc]
    intro x y
    obtain ⟨g1, g2, g3⟩ := hI x y
    dsimp only
    refine ⟨?_, ?_, g3⟩ <;> simp only [Function.update_apply] <;> grind

lemma inv_applies (Mk : Market D H) (ab : Bool) (i : D ⊕ H) (s : State D H) (hI : Inv s) :
    Inv (applies Mk ab i s).1 := by
  rcases i with d | h
  · exact inv_applies_inl Mk ab d s hI
  · exact inv_applies_inr Mk ab h s hI

lemma inv_step (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ab : Bool) (s : State D H) (hI : Inv s) :
    Inv (step Mk Φ ab s) := by
  unfold step
  split_ifs
  · exact hI
  split
  · exact inv_applies Mk ab _ s hI
  · exact inv_applies Mk ab _ s hI

lemma inv_run (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ord : ℕ → Bool) (t : ℕ) :
    Inv (run Mk Φ ord t) := by
  induction t with
  | zero => exact inv_init
  | succ n ih => exact inv_step Mk Φ (ord n) _ ih

end DworczakDACC.BudgetInv

namespace DworczakDACC.Claim2

open RuralHospitals DworczakDACC

variable {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

lemma bestM_le (Mk : Market D H) (d : D) (B : Finset H) :
    ∀ o' ∈ insert none (B.image some), Mk.docRank d (bestM Mk d B) ≤ Mk.docRank d o' := by
  unfold bestM
  exact Finset.choose_property
    (fun o => ∀ o' ∈ insert none (B.image some), Mk.docRank d o ≤ Mk.docRank d o') _ _

lemma bestW_le (Mk : Market D H) (h : H) (B : Finset D) :
    ∀ o' ∈ insert none (B.image some), Mk.hospRank h (bestW Mk h B) ≤ Mk.hospRank h o' := by
  unfold bestW
  exact Finset.choose_property
    (fun o => ∀ o' ∈ insert none (B.image some), Mk.hospRank h o ≤ Mk.hospRank h o') _ _

/-- Pushes of block "the man leaves his partner". -/
def pushA (s : State D H) (d0 : D) : List (D ⊕ H) :=
  match s.mateM d0 with
  | none => []
  | some h1 => if d0 ∈ s.appW h1 then [Sum.inr h1] else []

/-- Pushes of block "the woman leaves her partner". -/
def pushB (s : State D H) (h0 : H) : List (D ⊕ H) :=
  match s.mateW h0 with
  | none => []
  | some d1 => if h0 ∈ s.appM d1 then [Sum.inl d1] else []

/-- State after man `d0` is accepted by `h0`. -/
def accSt (s : State D H) (d0 : D) (h0 : H) : State D H :=
  { s with
    appW := Function.update s.appW h0 (insert d0 (s.appW h0))
    budW := fun x => if x = h0 then insert d0 (s.budW h0)
      else if s.mateM d0 = some x then (s.budW x).erase d0 else s.budW x
    budM := fun y => if s.mateW h0 = some y then (s.budM y).erase h0 else s.budM y
    mateM := fun y => if y = d0 then some h0 else if s.mateW h0 = some y then none else s.mateM y
    mateW := fun x => if x = h0 then some d0 else if s.mateM d0 = some x then none else s.mateW x }

lemma applies_inl_acc (Mk : Market D H) (ab : Bool) (s : State D H) (d0 : D) (h0 : H)
    (hb : bestM Mk d0 (s.budM d0) = some h0) (hne : s.mateM d0 ≠ some h0)
    (hacc : Mk.hospRank h0 (some d0) < Mk.hospRank h0 (s.mateW h0))
    (hne' : s.mateW h0 ≠ some d0) :
    (applies Mk ab (Sum.inl d0) s).1 = accSt s d0 h0 ∧
      (applies Mk ab (Sum.inl d0) s).2 =
        (if ab then pushB s h0 ++ pushA s d0 else pushA s d0 ++ pushB s h0) := by
  simp only [applies, hb, hne, if_false]
  rw [if_pos hacc]
  rcases hm : s.mateM d0 with _ | h1 <;> rcases hw : s.mateW h0 with _ | d1
  · cases ab <;> simp [hm, hw, accSt, pushA, pushB, funext_iff, Function.update_apply] <;> grind
  · have e2 : d1 ≠ d0 := fun h => hne' (h ▸ hw)
    cases ab <;> simp [hm, hw, accSt, pushA, pushB, funext_iff, Function.update_apply, e2,
      e2.symm] <;> grind
  · have e1 : h1 ≠ h0 := fun h => hne (h ▸ hm)
    cases ab <;> simp [hm, hw, accSt, pushA, pushB, funext_iff, Function.update_apply, e1,
      e1.symm] <;> grind
  · have e1 : h1 ≠ h0 := fun h => hne (h ▸ hm)
    have e2 : d1 ≠ d0 := fun h => hne' (h ▸ hw)
    cases ab <;> simp [hm, hw, accSt, pushA, pushB, funext_iff, Function.update_apply, e1,
      e1.symm, e2, e2.symm] <;> grind

lemma applies_inl_rej (Mk : Market D H) (ab : Bool) (s : State D H) (d0 : D) (h0 : H)
    (hb : bestM Mk d0 (s.budM d0) = some h0) (hne : s.mateM d0 ≠ some h0)
    (hacc : ¬ Mk.hospRank h0 (some d0) < Mk.hospRank h0 (s.mateW h0)) :
    applies Mk ab (Sum.inl d0) s =
      ({ s with
          appW := Function.update s.appW h0 (insert d0 (s.appW h0))
          budW := Function.update s.budW h0 (insert d0 (s.budW h0))
          budM := Function.update s.budM d0 ((s.budM d0).erase h0) }, []) := by
  simp only [applies, hb, hne, if_false]
  rw [if_neg hacc]

/-- State after woman `h0` is accepted by `d0`. -/
def accStW (s : State D H) (h0 : H) (d0 : D) : State D H :=
  { s with
    appM := Function.update s.appM d0 (insert h0 (s.appM d0))
    budM := fun y => if y = d0 then insert h0 (s.budM d0)
      else if s.mateW h0 = some y then (s.budM y).erase h0 else s.budM y
    budW := fun x => if s.mateM d0 = some x then (s.budW x).erase d0 else s.budW x
    mateM := fun y => if y = d0 then some h0 else if s.mateW h0 = some y then none else s.mateM y
    mateW := fun x => if x = h0 then some d0 else if s.mateM d0 = some x then none else s.mateW x }

lemma applies_inr_acc (Mk : Market D H) (ab : Bool) (s : State D H) (h0 : H) (d0 : D)
    (hb : bestW Mk h0 (s.budW h0) = some d0) (hne : s.mateW h0 ≠ some d0)
    (hacc : Mk.docRank d0 (some h0) < Mk.docRank d0 (s.mateM d0))
    (hne' : s.mateM d0 ≠ some h0) :
    (applies Mk ab (Sum.inr h0) s).1 = accStW s h0 d0 ∧
      (applies Mk ab (Sum.inr h0) s).2 =
        (if ab then pushA s d0 ++ pushB s h0 else pushB s h0 ++ pushA s d0) := by
  simp only [applies, hb, hne, if_false]
  rw [if_pos hacc]
  rcases hm : s.mateM d0 with _ | h1 <;> rcases hw : s.mateW h0 with _ | d1
  · cases ab <;> simp [hm, hw, accStW, pushA, pushB, funext_iff, Function.update_apply] <;> grind
  · have e2 : d1 ≠ d0 := fun h => hne (h ▸ hw)
    cases ab <;> simp [hm, hw, accStW, pushA, pushB, funext_iff, Function.update_apply, e2,
      e2.symm] <;> grind
  · have e1 : h1 ≠ h0 := fun h => hne' (h ▸ hm)
    cases ab <;> simp [hm, hw, accStW, pushA, pushB, funext_iff, Function.update_apply, e1,
      e1.symm] <;> grind
  · have e1 : h1 ≠ h0 := fun h => hne' (h ▸ hm)
    have e2 : d1 ≠ d0 := fun h => hne (h ▸ hw)
    cases ab <;> simp [hm, hw, accStW, pushA, pushB, funext_iff, Function.update_apply, e1,
      e1.symm, e2, e2.symm] <;> grind

lemma applies_inr_rej (Mk : Market D H) (ab : Bool) (s : State D H) (h0 : H) (d0 : D)
    (hb : bestW Mk h0 (s.budW h0) = some d0) (hne : s.mateW h0 ≠ some d0)
    (hacc : ¬ Mk.docRank d0 (some h0) < Mk.docRank d0 (s.mateM d0)) :
    applies Mk ab (Sum.inr h0) s =
      ({ s with
          appM := Function.update s.appM d0 (insert h0 (s.appM d0))
          budM := Function.update s.budM d0 (insert h0 (s.budM d0))
          budW := Function.update s.budW h0 ((s.budW h0).erase d0) }, []) := by
  simp only [applies, hb, hne, if_false]
  rw [if_neg hacc]

def Stk (s : State D H) : Prop :=
  s.stack = [] ∨ (∃ d, s.stack = [Sum.inl d] ∧ s.mateM d = none) ∨
    (∃ h, s.stack = [Sum.inr h] ∧ s.mateW h = none)

/-- If `d` applied to `h` and is still in `B_h`, everything in `B_d` above `h` applied to `d`
and, unless `d` is on the stack, is no better than `µ(d)`. -/
def PM (Mk : Market D H) (s : State D H) : Prop :=
  ∀ d h h', d ∈ s.appW h → d ∈ s.budW h → h' ∈ s.budM d →
    Mk.docRank d (some h') < Mk.docRank d (some h) →
    h' ∈ s.appM d ∧ (Sum.inl d ∈ s.stack ∨ Mk.docRank d (s.mateM d) ≤ Mk.docRank d (some h'))

def PW (Mk : Market D H) (s : State D H) : Prop :=
  ∀ h d d', h ∈ s.appM d → h ∈ s.budM d → d' ∈ s.budW h →
    Mk.hospRank h (some d') < Mk.hospRank h (some d) →
    d' ∈ s.appW h ∧ (Sum.inr h ∈ s.stack ∨ Mk.hospRank h (s.mateW h) ≤ Mk.hospRank h (some d'))

def Inv2 (Mk : Market D H) (s : State D H) : Prop :=
  BudgetInv.Inv s ∧ Stk s ∧ PM Mk s ∧ PW Mk s

lemma bestM_le' (Mk : Market D H) (d : D) (B : Finset H) (h0 h : H)
    (hb : bestM Mk d B = some h0) (hh : h ∈ B) : Mk.docRank d (some h0) ≤ Mk.docRank d (some h) := by
  have := bestM_le Mk d B (some h) (by simp [hh]); rwa [hb] at this

lemma bestM_lt (Mk : Market D H) (d : D) (B : Finset H) (h0 h : H)
    (hb : bestM Mk d B = some h0) (hh : h ∈ B) (hne : h ≠ h0) :
    Mk.docRank d (some h0) < Mk.docRank d (some h) := by
  have := bestM_le' Mk d B h0 h hb hh
  have : Mk.docRank d (some h0) ≠ Mk.docRank d (some h) := fun e => hne
    (Option.some_injective _ (Mk.docRank_injective d e)).symm
  omega

lemma bestM_none_le (Mk : Market D H) (d : D) (B : Finset H) (h : H)
    (hb : bestM Mk d B = none) (hh : h ∈ B) : Mk.docRank d none ≤ Mk.docRank d (some h) := by
  have := bestM_le Mk d B (some h) (by simp [hh]); rwa [hb] at this

lemma bestW_le' (Mk : Market D H) (h : H) (B : Finset D) (d0 d : D)
    (hb : bestW Mk h B = some d0) (hd : d ∈ B) : Mk.hospRank h (some d0) ≤ Mk.hospRank h (some d) := by
  have := bestW_le Mk h B (some d) (by simp [hd]); rwa [hb] at this

lemma bestW_lt (Mk : Market D H) (h : H) (B : Finset D) (d0 d : D)
    (hb : bestW Mk h B = some d0) (hd : d ∈ B) (hne : d ≠ d0) :
    Mk.hospRank h (some d0) < Mk.hospRank h (some d) := by
  have := bestW_le' Mk h B d0 d hb hd
  have : Mk.hospRank h (some d0) ≠ Mk.hospRank h (some d) := fun e => hne
    (Option.some_injective _ (Mk.hospRank_injective h e)).symm
  omega

lemma bestW_none_le (Mk : Market D H) (h : H) (B : Finset D) (d : D)
    (hb : bestW Mk h B = none) (hd : d ∈ B) : Mk.hospRank h none ≤ Mk.hospRank h (some d) := by
  have := bestW_le Mk h B (some d) (by simp [hd]); rwa [hb] at this

lemma acc_inl (Mk : Market D H) (s : State D H) (d0 : D) (h0 : H) (hI : Inv2 Mk s)
    (hstk : s.stack = [] ∨ (s.stack = [Sum.inl d0] ∧ s.mateM d0 = none))
    (hb : bestM Mk d0 (s.budM d0) = some h0) (hne : s.mateM d0 ≠ some h0)
    (hacc : Mk.hospRank h0 (some d0) < Mk.hospRank h0 (s.mateW h0)) :
    pushA s d0 = [] ∧ Stk { accSt s d0 h0 with stack := pushB s h0 } ∧
      PM Mk { accSt s d0 h0 with stack := pushB s h0 } ∧
      PW Mk { accSt s d0 h0 with stack := pushB s h0 } := by
  obtain ⟨hB, -, hM, hW⟩ := hI
  have hsl : ∀ x, Sum.inl x ∈ s.stack → x = d0 ∧ s.mateM d0 = none := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have hsr : ∀ x, Sum.inr x ∉ s.stack := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have hmem := BudgetInv.bestM_mem Mk d0 _ h0 hb
  have hw0 : s.mateW h0 ≠ some d0 := fun e => hne (((hB d0 h0).2.2).2 e)
  -- J1: the proposer did not apply to its partner
  have hA : ∀ h1, s.mateM d0 = some h1 → d0 ∉ s.appW h1 := by
    intro h1 hm happ
    have h10 : h1 ≠ h0 := fun e => hne (e ▸ hm)
    obtain ⟨-, hbd⟩ := (hB d0 h1).2.1 hm
    have hlt := bestM_lt Mk d0 _ h0 h1 hb ((hB d0 h1).2.1 hm).1 h10
    rcases (hM d0 h1 h0 happ hbd hmem hlt).2 with hx | hx
    · have := (hsl d0 hx).2; rw [this] at hm; cases hm
    · rw [hm] at hx; omega
  have hpA : pushA s d0 = [] := by
    unfold pushA; split
    · rfl
    · rename_i h1 hm; simp [hA h1 hm]
  refine ⟨hpA, ?_, ?_, ?_⟩
  · -- Stk
    unfold Stk pushB; dsimp only
    split
    · left; rfl
    · rename_i d1 hw
      have hd1 : d1 ≠ d0 := fun e => hw0 (e ▸ hw)
      split_ifs
      · right; left; exact ⟨d1, rfl, by simp [accSt, hd1, hw]⟩
      · left; rfl
  · -- PM
    intro d h h' ha hbw hbm hlt
    simp only [accSt] at ha hbw hbm ⊢
    by_cases hd : d = d0
    · subst hd
      simp only [if_true, hw0, if_false] at hbm ⊢
      refine ⟨?_, Or.inr (bestM_le' Mk d _ h0 h' hb hbm)⟩
      by_cases hh : h = h0
      · subst hh; have := bestM_le' Mk d _ h h' hb hbm; omega
      · rw [Function.update_of_ne hh] at ha
        rw [if_neg hh] at hbw
        have hbw' : d ∈ s.budW h := by split_ifs at hbw <;> simp_all
        exact (hM d h h' ha hbw' hbm hlt).1
    · rw [Function.update_apply] at ha
      have ha' : d ∈ s.appW h := by split_ifs at ha <;> simp_all
      have hbw' : d ∈ s.budW h := by split_ifs at hbw <;> simp_all
      simp only [hd, if_false]
      by_cases hwd : s.mateW h0 = some d
      · simp only [hwd, if_true] at hbm ⊢
        have hbm' := (Finset.mem_erase.1 hbm).2
        have hmd : s.mateM d = some h0 := ((hB d h0).2.2).2 hwd
        obtain ⟨g1, g2⟩ := hM d h h' ha' hbw' hbm' hlt
        refine ⟨g1, ?_⟩
        rcases g2 with g2 | g2
        · exact absurd (hsl d g2).1 hd
        by_cases happ : h0 ∈ s.appM d
        · left; simp [pushB, hwd, happ]
        · exfalso; rw [hmd] at g2
          exact happ (hM d h h0 ha' hbw' ((hB d h0).2.1 hmd).1 (by omega)).1
      · simp only [hwd, if_false] at hbm ⊢
        obtain ⟨g1, g2⟩ := hM d h h' ha' hbw' hbm hlt
        refine ⟨g1, Or.inr ?_⟩
        rcases g2 with g2 | g2
        · exact absurd (hsl d g2).1 hd
        · exact g2
  · -- PW
    intro h d d' ha hbm hbw hlt
    simp only [accSt] at ha hbm hbw ⊢
    have hbm' : h ∈ s.budM d := by split_ifs at hbm <;> simp_all
    by_cases hh : h = h0
    · subst hh
      simp only [if_true] at hbw ⊢
      by_cases hd' : d' = d0
      · subst hd'; simp
      · have hbw' : d' ∈ s.budW h := by simpa [hd'] using hbw
        obtain ⟨g1, g2⟩ := hW h d d' ha hbm' hbw' hlt
        refine ⟨by simp [g1], Or.inr ?_⟩
        rcases g2 with g2 | g2
        · exact absurd g2 (hsr h)
        · omega
    · rw [Function.update_of_ne hh]
      simp only [hh, if_false] at hbw ⊢
      by_cases hmh : s.mateM d0 = some h
      · simp only [hmh, if_true] at hbw ⊢
        have hd' : d' ≠ d0 := fun e => by simp [e] at hbw
        have hbw' := (Finset.mem_erase.1 hbw).2
        obtain ⟨g1, g2⟩ := hW h d d' ha hbm' hbw' hlt
        refine ⟨g1, ?_⟩
        rcases g2 with g2 | g2
        · exact absurd g2 (hsr h)
        exfalso
        have hwh : s.mateW h = some d0 := ((hB d0 h).2.2).1 hmh
        rw [hwh] at g2
        exact hA h hmh (hW h d d0 ha hbm' ((hB d0 h).2.1 hmh).2 (by omega)).1
      · simp only [hmh, if_false] at hbw ⊢
        obtain ⟨g1, g2⟩ := hW h d d' ha hbm' hbw hlt
        refine ⟨g1, Or.inr ?_⟩
        rcases g2 with g2 | g2
        · exact absurd g2 (hsr h)
        · exact g2

lemma acc_inr (Mk : Market D H) (s : State D H) (h0 : H) (d0 : D) (hI : Inv2 Mk s)
    (hstk : s.stack = [] ∨ (s.stack = [Sum.inr h0] ∧ s.mateW h0 = none))
    (hb : bestW Mk h0 (s.budW h0) = some d0) (hne : s.mateW h0 ≠ some d0)
    (hacc : Mk.docRank d0 (some h0) < Mk.docRank d0 (s.mateM d0)) :
    pushB s h0 = [] ∧ Stk { accStW s h0 d0 with stack := pushA s d0 } ∧
      PM Mk { accStW s h0 d0 with stack := pushA s d0 } ∧
      PW Mk { accStW s h0 d0 with stack := pushA s d0 } := by
  obtain ⟨hB, -, hM, hW⟩ := hI
  have hsr : ∀ x, Sum.inr x ∈ s.stack → x = h0 ∧ s.mateW h0 = none := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have hsl : ∀ x, Sum.inl x ∉ s.stack := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have hmem := BudgetInv.bestW_mem Mk h0 _ d0 hb
  have hm0 : s.mateM d0 ≠ some h0 := fun e => hne (((hB d0 h0).2.2).1 e)
  have hA : ∀ d1, s.mateW h0 = some d1 → h0 ∉ s.appM d1 := by
    intro d1 hw happ
    have h10 : d1 ≠ d0 := fun e => hne (e ▸ hw)
    have hmd1 : s.mateM d1 = some h0 := ((hB d1 h0).2.2).2 hw
    obtain ⟨hbd, hbd'⟩ := (hB d1 h0).2.1 hmd1
    have hlt := bestW_lt Mk h0 _ d0 d1 hb hbd' h10
    rcases (hW h0 d1 d0 happ hbd hmem hlt).2 with hx | hx
    · have := (hsr h0 hx).2; rw [this] at hw; cases hw
    · rw [hw] at hx; omega
  have hpB : pushB s h0 = [] := by
    unfold pushB; split
    · rfl
    · rename_i d1 hw; simp [hA d1 hw]
  refine ⟨hpB, ?_, ?_, ?_⟩
  · unfold Stk pushA; dsimp only
    split
    · left; rfl
    · rename_i h1 hm
      have hh1 : h1 ≠ h0 := fun e => hm0 (e ▸ hm)
      split_ifs
      · right; right; exact ⟨h1, rfl, by simp [accStW, hh1, hm]⟩
      · left; rfl
  · -- PM
    intro d h h' ha hbw hbm hlt
    simp only [accStW] at ha hbw hbm ⊢
    have hbw' : d ∈ s.budW h := by split_ifs at hbw <;> simp_all
    by_cases hd : d = d0
    · subst hd
      simp only [if_true] at hbm ⊢
      by_cases hh' : h' = h0
      · subst hh'; simp
      · have hbm' : h' ∈ s.budM d := by simpa [hh'] using hbm
        obtain ⟨g1, g2⟩ := hM d h h' ha hbw' hbm' hlt
        refine ⟨by simp [g1], Or.inr ?_⟩
        rcases g2 with g2 | g2
        · exact absurd g2 (hsl d)
        · omega
    · rw [Function.update_of_ne hd]
      simp only [hd, if_false] at hbm ⊢
      by_cases hwd : s.mateW h0 = some d
      · simp only [hwd, if_true] at hbm ⊢
        have hh' : h' ≠ h0 := fun e => by simp [e] at hbm
        have hbm' := (Finset.mem_erase.1 hbm).2
        obtain ⟨g1, g2⟩ := hM d h h' ha hbw' hbm' hlt
        refine ⟨g1, ?_⟩
        rcases g2 with g2 | g2
        · exact absurd g2 (hsl d)
        exfalso
        have hmd : s.mateM d = some h0 := ((hB d h0).2.2).2 hwd
        rw [hmd] at g2
        exact hA d hwd (hM d h h0 ha hbw' ((hB d h0).2.1 hmd).1 (by omega)).1
      · simp only [hwd, if_false] at hbm ⊢
        obtain ⟨g1, g2⟩ := hM d h h' ha hbw' hbm hlt
        refine ⟨g1, Or.inr ?_⟩
        rcases g2 with g2 | g2
        · exact absurd g2 (hsl d)
        · exact g2
  · -- PW
    intro h d d' ha hbm hbw hlt
    simp only [accStW] at ha hbm hbw ⊢
    by_cases hh : h = h0
    · subst hh
      simp only [if_true, hm0, if_false] at hbw ⊢
      refine ⟨?_, Or.inr (bestW_le' Mk h _ d0 d' hb hbw)⟩
      by_cases hd : d = d0
      · subst hd; have := bestW_le' Mk h _ d d' hb hbw; omega
      · rw [Function.update_of_ne hd] at ha
        rw [if_neg hd] at hbm
        have hbm' : h ∈ s.budM d := by split_ifs at hbm <;> simp_all
        exact (hW h d d' ha hbm' hbw hlt).1
    · rw [Function.update_apply] at ha
      have ha' : h ∈ s.appM d := by split_ifs at ha <;> simp_all
      have hbm' : h ∈ s.budM d := by split_ifs at hbm <;> simp_all
      simp only [hh, if_false]
      by_cases hmh : s.mateM d0 = some h
      · simp only [hmh, if_true] at hbw ⊢
        have hbw' := (Finset.mem_erase.1 hbw).2
        have hwh : s.mateW h = some d0 := ((hB d0 h).2.2).1 hmh
        obtain ⟨g1, g2⟩ := hW h d d' ha' hbm' hbw' hlt
        refine ⟨g1, ?_⟩
        rcases g2 with g2 | g2
        · exact absurd (hsr h g2).1 hh
        by_cases happ : d0 ∈ s.appW h
        · left; simp [pushA, hmh, happ]
        · exfalso; rw [hwh] at g2
          exact happ (hW h d d0 ha' hbm' ((hB d0 h).2.1 hmh).2 (by omega)).1
      · simp only [hmh, if_false] at hbw ⊢
        obtain ⟨g1, g2⟩ := hW h d d' ha' hbm' hbw hlt
        refine ⟨g1, Or.inr ?_⟩
        rcases g2 with g2 | g2
        · exact absurd (hsr h g2).1 hh
        · exact g2

lemma PM_restack (Mk : Market D H) (s : State D H) (L : List (D ⊕ H)) (n : ℕ) (hM : PM Mk s)
    (h : ∀ d, Sum.inl d ∈ s.stack → Sum.inl d ∉ L →
      ∀ h' ∈ s.budM d, Mk.docRank d (s.mateM d) ≤ Mk.docRank d (some h')) :
    PM Mk { s with stack := L, round := n } := by
  intro d x h' ha hb hbm hlt
  obtain ⟨g1, g2⟩ := hM d x h' ha hb hbm hlt
  refine ⟨g1, ?_⟩
  rcases g2 with g2 | g2
  · by_cases hL : Sum.inl d ∈ L
    · exact Or.inl hL
    · exact Or.inr (h d g2 hL h' hbm)
  · exact Or.inr g2

lemma PW_restack (Mk : Market D H) (s : State D H) (L : List (D ⊕ H)) (n : ℕ) (hW : PW Mk s)
    (h : ∀ x, Sum.inr x ∈ s.stack → Sum.inr x ∉ L →
      ∀ d' ∈ s.budW x, Mk.hospRank x (s.mateW x) ≤ Mk.hospRank x (some d')) :
    PW Mk { s with stack := L, round := n } := by
  intro x d d' ha hb hbm hlt
  obtain ⟨g1, g2⟩ := hW x d d' ha hb hbm hlt
  refine ⟨g1, ?_⟩
  rcases g2 with g2 | g2
  · by_cases hL : Sum.inr x ∈ L
    · exact Or.inl hL
    · exact Or.inr (h x g2 hL d' hbm)
  · exact Or.inr g2

lemma step_inl (Mk : Market D H) (ab : Bool) (s : State D H) (d0 : D) (hI : Inv2 Mk s)
    (hstk : s.stack = [] ∨ (s.stack = [Sum.inl d0] ∧ s.mateM d0 = none)) (X : List (D ⊕ H))
    (hX : X = [] ∨ (X = [Sum.inl d0] ∧ s.stack = [Sum.inl d0] ∧
      (applies Mk ab (Sum.inl d0) s).1.mateM d0 = none))
    (hX3 : s.stack = [Sum.inl d0] → X = [] →
      ((applies Mk ab (Sum.inl d0) s).1.mateM d0).isSome ∨ bestM Mk d0 ((applies Mk ab (Sum.inl d0) s).1.budM d0) = none) (n : ℕ) :
    Inv2 Mk { (applies Mk ab (Sum.inl d0) s).1 with
      stack := (applies Mk ab (Sum.inl d0) s).2 ++ X, round := n } := by
  have hBI := BudgetInv.inv_applies Mk ab (Sum.inl d0) s hI.1
  obtain ⟨hB, hS, hM, hW⟩ := hI
  have hsl : ∀ x, Sum.inl x ∈ s.stack → x = d0 ∧ s.stack = [Sum.inl d0] ∧ s.mateM d0 = none := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have hsr : ∀ x, Sum.inr x ∉ s.stack := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  -- trivial cases: the state is unchanged
  have triv : applies Mk ab (Sum.inl d0) s = (s, []) →
      Inv2 Mk { s with stack := X, round := n } := by
    intro e
    rw [e] at hX hX3
    refine ⟨hB, ?_, ?_, PW_restack Mk s X n hW (fun x hx => absurd hx (hsr x))⟩
    · rcases hX with rfl | ⟨rfl, -, h2⟩
      · left; rfl
      · right; left; exact ⟨d0, rfl, h2⟩
    · refine PM_restack Mk s X n hM (fun d hd hL h' hh' => ?_)
      obtain ⟨rfl, hs, hm⟩ := hsl d hd
      have hX0 : X = [] := by
        rcases hX with h | ⟨rfl, -⟩
        · exact h
        · simp at hL
      rw [hm]; exact bestM_none_le Mk d _ h' ((hX3 hs hX0).resolve_left (by simp [hm])) hh'
  rcases hb : bestM Mk d0 (s.budM d0) with _ | h0
  · have e : applies Mk ab (Sum.inl d0) s = (s, []) := by simp only [applies, hb]
    rw [e]; exact triv e
  by_cases hne : s.mateM d0 = some h0
  · have e : applies Mk ab (Sum.inl d0) s = (s, []) := by simp only [applies, hb, hne, if_true]
    rw [e]; exact triv e
  have hmem := BudgetInv.bestM_mem Mk d0 _ h0 hb
  by_cases hacc : Mk.hospRank h0 (some d0) < Mk.hospRank h0 (s.mateW h0)
  · have hw0 : s.mateW h0 ≠ some d0 := fun e => hne (((hB d0 h0).2.2).2 e)
    obtain ⟨e1, e2⟩ := applies_inl_acc Mk ab s d0 h0 hb hne hacc hw0
    obtain ⟨hpA, k1, k2, k3⟩ := acc_inl Mk s d0 h0 ⟨hB, hS, hM, hW⟩ hstk hb hne hacc
    have hX0 : X = [] := by
      rcases hX with h | ⟨-, -, h⟩
      · exact h
      · rw [e1] at h; simp [accSt] at h
    rw [e1] at hBI
    rw [e1, e2, hX0, hpA]
    have hL : (if ab then pushB s h0 ++ [] else [] ++ pushB s h0) ++ [] = pushB s h0 := by
      cases ab <;> simp
    rw [hL]
    exact ⟨hBI, k1, k2, k3⟩
  · have e := applies_inl_rej Mk ab s d0 h0 hb hne hacc
    rw [e] at hBI hX hX3 ⊢
    dsimp only at hX hX3 ⊢
    refine ⟨hBI, ?_, ?_, ?_⟩
    · rcases hX with rfl | ⟨rfl, -, h2⟩
      · left; rfl
      · right; left; exact ⟨d0, rfl, h2⟩
    · intro d h h' ha hbw hbm hlt
      dsimp only at ha hbw hbm ⊢
      by_cases hdh : d = d0 ∧ h = h0
      · obtain ⟨rfl, rfl⟩ := hdh
        simp only [Function.update_self, Finset.mem_erase] at hbm
        have := bestM_le' Mk d _ h h' hb hbm.2; omega
      have ha' : d ∈ s.appW h := by
        rw [Function.update_apply] at ha; split_ifs at ha with hh
        · subst hh; simp only [Finset.mem_insert] at ha
          rcases ha with ha | ha
          · exact absurd ⟨ha, rfl⟩ hdh
          · exact ha
        · exact ha
      have hbw' : d ∈ s.budW h := by
        rw [Function.update_apply] at hbw; split_ifs at hbw with hh
        · subst hh; simp only [Finset.mem_insert] at hbw
          rcases hbw with hbw | hbw
          · exact absurd ⟨hbw, rfl⟩ hdh
          · exact hbw
        · exact hbw
      have hbm' : h' ∈ s.budM d := by
        rw [Function.update_apply] at hbm; split_ifs at hbm with hh
        · subst hh; exact (Finset.mem_erase.1 hbm).2
        · exact hbm
      obtain ⟨g1, g2⟩ := hM d h h' ha' hbw' hbm' hlt
      refine ⟨g1, ?_⟩
      rcases g2 with g2 | g2
      · obtain ⟨rfl, hs, hm⟩ := hsl d g2
        rcases hX with rfl | ⟨rfl, -⟩
        · right; rw [hm]
          exact bestM_none_le Mk d _ h' ((hX3 hs rfl).resolve_left (by simp [hm])) hbm
        · left; simp
      · exact Or.inr g2
    · intro h d d' ha hbm hbw hlt
      dsimp only at ha hbm hbw ⊢
      have hbm' : h ∈ s.budM d := by
        rw [Function.update_apply] at hbm; split_ifs at hbm with hh
        · subst hh; exact (Finset.mem_erase.1 hbm).2
        · exact hbm
      by_cases hhd : h = h0 ∧ d' = d0
      · obtain ⟨rfl, rfl⟩ := hhd
        refine ⟨by simp, Or.inr (by omega)⟩
      have hbw' : d' ∈ s.budW h := by
        rw [Function.update_apply] at hbw; split_ifs at hbw with hh
        · subst hh; simp only [Finset.mem_insert] at hbw
          rcases hbw with hbw | hbw
          · exact absurd ⟨rfl, hbw⟩ hhd
          · exact hbw
        · exact hbw
      obtain ⟨g1, g2⟩ := hW h d d' ha hbm' hbw' hlt
      refine ⟨?_, ?_⟩
      · rw [Function.update_apply]; split_ifs with hh
        · subst hh; exact Finset.mem_insert_of_mem g1
        · exact g1
      rcases g2 with g2 | g2
      · exact absurd g2 (hsr h)
      · exact Or.inr g2

lemma step_inr (Mk : Market D H) (ab : Bool) (s : State D H) (h0 : H) (hI : Inv2 Mk s)
    (hstk : s.stack = [] ∨ (s.stack = [Sum.inr h0] ∧ s.mateW h0 = none)) (X : List (D ⊕ H))
    (hX : X = [] ∨ (X = [Sum.inr h0] ∧ s.stack = [Sum.inr h0] ∧
      (applies Mk ab (Sum.inr h0) s).1.mateW h0 = none))
    (hX3 : s.stack = [Sum.inr h0] → X = [] →
      ((applies Mk ab (Sum.inr h0) s).1.mateW h0).isSome ∨ bestW Mk h0 ((applies Mk ab (Sum.inr h0) s).1.budW h0) = none) (n : ℕ) :
    Inv2 Mk { (applies Mk ab (Sum.inr h0) s).1 with
      stack := (applies Mk ab (Sum.inr h0) s).2 ++ X, round := n } := by
  have hBI := BudgetInv.inv_applies Mk ab (Sum.inr h0) s hI.1
  obtain ⟨hB, hS, hM, hW⟩ := hI
  have hsr : ∀ x, Sum.inr x ∈ s.stack → x = h0 ∧ s.stack = [Sum.inr h0] ∧ s.mateW h0 = none := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have hsl : ∀ x, Sum.inl x ∉ s.stack := by
    intro x hx; rcases hstk with e | ⟨e, e'⟩ <;> rw [e] at hx <;> simp_all
  have triv : applies Mk ab (Sum.inr h0) s = (s, []) →
      Inv2 Mk { s with stack := X, round := n } := by
    intro e
    rw [e] at hX hX3
    refine ⟨hB, ?_, PM_restack Mk s X n hM (fun x hx => absurd hx (hsl x)), ?_⟩
    · rcases hX with rfl | ⟨rfl, -, h2⟩
      · left; rfl
      · right; right; exact ⟨h0, rfl, h2⟩
    · refine PW_restack Mk s X n hW (fun h hh hL d' hd' => ?_)
      obtain ⟨rfl, hs, hm⟩ := hsr h hh
      have hX0 : X = [] := by
        rcases hX with h | ⟨rfl, -⟩
        · exact h
        · simp at hL
      rw [hm]; exact bestW_none_le Mk h _ d' ((hX3 hs hX0).resolve_left (by simp [hm])) hd'
  rcases hb : bestW Mk h0 (s.budW h0) with _ | d0
  · have e : applies Mk ab (Sum.inr h0) s = (s, []) := by simp only [applies, hb]
    rw [e]; exact triv e
  by_cases hne : s.mateW h0 = some d0
  · have e : applies Mk ab (Sum.inr h0) s = (s, []) := by simp only [applies, hb, hne, if_true]
    rw [e]; exact triv e
  have hmem := BudgetInv.bestW_mem Mk h0 _ d0 hb
  by_cases hacc : Mk.docRank d0 (some h0) < Mk.docRank d0 (s.mateM d0)
  · have hm0 : s.mateM d0 ≠ some h0 := fun e => hne (((hB d0 h0).2.2).1 e)
    obtain ⟨e1, e2⟩ := applies_inr_acc Mk ab s h0 d0 hb hne hacc hm0
    obtain ⟨hpB, k1, k2, k3⟩ := acc_inr Mk s h0 d0 ⟨hB, hS, hM, hW⟩ hstk hb hne hacc
    have hX0 : X = [] := by
      rcases hX with h | ⟨-, -, h⟩
      · exact h
      · rw [e1] at h; simp [accStW] at h
    rw [e1] at hBI
    rw [e1, e2, hX0, hpB]
    have hL : (if ab then pushA s d0 ++ [] else [] ++ pushA s d0) ++ [] = pushA s d0 := by
      cases ab <;> simp
    rw [hL]
    exact ⟨hBI, k1, k2, k3⟩
  · have e := applies_inr_rej Mk ab s h0 d0 hb hne hacc
    rw [e] at hBI hX hX3 ⊢
    dsimp only at hX hX3 ⊢
    refine ⟨hBI, ?_, ?_, ?_⟩
    · rcases hX with rfl | ⟨rfl, -, h2⟩
      · left; rfl
      · right; right; exact ⟨h0, rfl, h2⟩
    · intro d h h' ha hbw hbm hlt
      dsimp only at ha hbw hbm ⊢
      have hbw' : d ∈ s.budW h := by
        rw [Function.update_apply] at hbw; split_ifs at hbw with hh
        · subst hh; exact (Finset.mem_erase.1 hbw).2
        · exact hbw
      by_cases hdh : d = d0 ∧ h' = h0
      · obtain ⟨rfl, rfl⟩ := hdh
        refine ⟨by simp, Or.inr (by omega)⟩
      have hbm' : h' ∈ s.budM d := by
        rw [Function.update_apply] at hbm; split_ifs at hbm with hh
        · subst hh; simp only [Finset.mem_insert] at hbm
          rcases hbm with hbm | hbm
          · exact absurd ⟨rfl, hbm⟩ hdh
          · exact hbm
        · exact hbm
      obtain ⟨g1, g2⟩ := hM d h h' ha hbw' hbm' hlt
      refine ⟨?_, ?_⟩
      · rw [Function.update_apply]; split_ifs with hh
        · subst hh; exact Finset.mem_insert_of_mem g1
        · exact g1
      rcases g2 with g2 | g2
      · exact absurd g2 (hsl d)
      · exact Or.inr g2
    · intro h d d' ha hbm hbw hlt
      dsimp only at ha hbm hbw ⊢
      by_cases hhd : h = h0 ∧ d = d0
      · obtain ⟨rfl, rfl⟩ := hhd
        simp only [Function.update_self, Finset.mem_erase] at hbw
        have := bestW_le' Mk h _ d d' hb hbw.2; omega
      have ha' : h ∈ s.appM d := by
        rw [Function.update_apply] at ha; split_ifs at ha with hh
        · subst hh; simp only [Finset.mem_insert] at ha
          rcases ha with ha | ha
          · exact absurd ⟨ha, rfl⟩ hhd
          · exact ha
        · exact ha
      have hbm' : h ∈ s.budM d := by
        rw [Function.update_apply] at hbm; split_ifs at hbm with hh
        · subst hh; simp only [Finset.mem_insert] at hbm
          rcases hbm with hbm | hbm
          · exact absurd ⟨hbm, rfl⟩ hhd
          · exact hbm
        · exact hbm
      have hbw' : d' ∈ s.budW h := by
        rw [Function.update_apply] at hbw; split_ifs at hbw with hh
        · subst hh; exact (Finset.mem_erase.1 hbw).2
        · exact hbw
      obtain ⟨g1, g2⟩ := hW h d d' ha' hbm' hbw' hlt
      refine ⟨g1, ?_⟩
      rcases g2 with g2 | g2
      · obtain ⟨rfl, hs, hm⟩ := hsr h g2
        rcases hX with rfl | ⟨rfl, -⟩
        · right; rw [hm]
          exact bestW_none_le Mk h _ d' ((hX3 hs rfl).resolve_left (by simp [hm])) hbw
        · left; simp
      · exact Or.inr g2

lemma inv2_step (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ab : Bool) (s : State D H)
    (hI : Inv2 Mk s) : Inv2 Mk (step Mk Φ ab s) := by
  unfold step
  split_ifs with hst
  · exact hI
  rcases hI.2.1 with e | ⟨d0, e, hm⟩ | ⟨h0, e, hm⟩
  · simp only [e]
    rcases hΦ : Φ s.round with d0 | h0
    · have := step_inl Mk ab s d0 hI (Or.inl e) [] (Or.inl rfl) (fun h => by simp [e] at h)
        (s.round + 1)
      simp only [List.append_nil] at this; exact this
    · have := step_inr Mk ab s h0 hI (Or.inl e) [] (Or.inl rfl) (fun h => by simp [e] at h)
        (s.round + 1)
      simp only [List.append_nil] at this; exact this
  · simp only [e]
    by_cases hd : (((applies Mk ab (Sum.inl d0) s).1.mateM d0).isSome ||
        (bestM Mk d0 ((applies Mk ab (Sum.inl d0) s).1.budM d0)).isNone) = true
    · rw [if_pos hd]
      refine step_inl Mk ab s d0 hI (Or.inr ⟨e, hm⟩) [] (Or.inl rfl) (fun _ _ => ?_) _
      simpa using hd
    · rw [if_neg hd]
      refine step_inl Mk ab s d0 hI (Or.inr ⟨e, hm⟩) [Sum.inl d0]
        (Or.inr ⟨rfl, e, ?_⟩) (fun _ h => by simp at h) _
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none] at hd
      simpa using hd.1
  · simp only [e]
    by_cases hd : (((applies Mk ab (Sum.inr h0) s).1.mateW h0).isSome ||
        (bestW Mk h0 ((applies Mk ab (Sum.inr h0) s).1.budW h0)).isNone) = true
    · rw [if_pos hd]
      refine step_inr Mk ab s h0 hI (Or.inr ⟨e, hm⟩) [] (Or.inl rfl) (fun _ _ => ?_) _
      simpa using hd
    · rw [if_neg hd]
      refine step_inr Mk ab s h0 hI (Or.inr ⟨e, hm⟩) [Sum.inr h0]
        (Or.inr ⟨rfl, e, ?_⟩) (fun _ h => by simp at h) _
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none] at hd
      simpa using hd.1

lemma inv2_init (Mk : Market D H) : Inv2 Mk (State.init D H) := by
  refine ⟨BudgetInv.inv_init, Or.inl rfl, ?_, ?_⟩
  · intro d h h' ha; simp [State.init] at ha
  · intro h d d' ha; simp [State.init] at ha

lemma inv2_run (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ord : ℕ → Bool) (t : ℕ) :
    Inv2 Mk (run Mk Φ ord t) := by
  induction t with
  | zero => exact inv2_init Mk
  | succ n ih => exact inv2_step Mk Φ (ord n) _ ih

/-- Men's budgets plus women's ranks of their partners: drops along a men's chain. -/
def muM (Mk : Market D H) (s : State D H) : ℕ :=
  ∑ d, (s.budM d).card + ∑ h, Mk.hospRank h (s.mateW h)

/-- Women's budgets plus men's ranks of their partners: drops along a women's chain. -/
def muW (Mk : Market D H) (s : State D H) : ℕ :=
  ∑ h, (s.budW h).card + ∑ d, Mk.docRank d (s.mateM d)

lemma chainM (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ab : Bool) (s : State D H) (d0 : D)
    (hst : ¬ Stopped Mk s) (e : s.stack = [Sum.inl d0]) (hm : s.mateM d0 = none) :
    (step Mk Φ ab s).stack = [] ∨
      ∃ d', (step Mk Φ ab s).stack = [Sum.inl d'] ∧ muM Mk (step Mk Φ ab s) < muM Mk s := by
  unfold step; rw [if_neg hst]; simp only [e]
  rcases hb : bestM Mk d0 (s.budM d0) with _ | h0
  · left; simp [applies, hb]
  have hne : s.mateM d0 ≠ some h0 := by simp [hm]
  have hmem := BudgetInv.bestM_mem Mk d0 _ h0 hb
  by_cases hacc : Mk.hospRank h0 (some d0) < Mk.hospRank h0 (s.mateW h0)
  · have hw0 : s.mateW h0 ≠ some d0 := by
      intro hw; rw [hw] at hacc; omega
    obtain ⟨e1, e2⟩ := applies_inl_acc Mk ab s d0 h0 hb hne hacc hw0
    have hpA : pushA s d0 = [] := by simp [pushA, hm]
    rw [e1, e2, hpA]
    have hX : (((accSt s d0 h0).mateM d0).isSome ||
        (bestM Mk d0 ((accSt s d0 h0).budM d0)).isNone) = true := by simp [accSt]
    rw [if_pos hX]
    have hL : (if ab then pushB s h0 ++ [] else [] ++ pushB s h0) ++ [] = pushB s h0 := by
      cases ab <;> simp
    rw [hL]
    have hlt : muM Mk (accSt s d0 h0) < muM Mk s := by
      unfold muM
      have k1 : ∑ d, ((accSt s d0 h0).budM d).card ≤ ∑ d, (s.budM d).card := by
        apply Finset.sum_le_sum; intro y _
        simp only [accSt]; split_ifs
        · exact Finset.card_erase_le
        · exact le_rfl
      have k2 : ∑ h, Mk.hospRank h ((accSt s d0 h0).mateW h) <
          ∑ h, Mk.hospRank h (s.mateW h) := by
        apply Finset.sum_lt_sum
        · intro x _; simp only [accSt, hm]
          split_ifs with hx
          · subst hx; exact hacc.le
          · simp_all
          · exact le_rfl
        · exact ⟨h0, Finset.mem_univ _, by simpa [accSt] using hacc⟩
      omega
    unfold pushB
    split
    · left; rfl
    · split_ifs
      · right; exact ⟨_, rfl, hlt⟩
      · left; rfl
  · rw [applies_inl_rej Mk ab s d0 h0 hb hne hacc]
    simp only [hm, Function.update_self, List.nil_append, Option.isSome_none,
      Bool.false_or]
    by_cases hn : bestM Mk d0 ((s.budM d0).erase h0) = none
    · left; simp [hn]
    · right
      refine ⟨d0, by simp [hn], ?_⟩
      unfold muM; dsimp only
      have k1 : ∑ d, (Function.update s.budM d0 ((s.budM d0).erase h0) d).card <
          ∑ d, (s.budM d).card := by
        apply Finset.sum_lt_sum
        · intro y _; rw [Function.update_apply]; split_ifs with hy
          · subst hy; exact Finset.card_erase_le
          · exact le_rfl
        · exact ⟨d0, Finset.mem_univ _, by simpa using Finset.card_erase_lt_of_mem hmem⟩
      omega

lemma chainW (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ab : Bool) (s : State D H) (h0 : H)
    (hst : ¬ Stopped Mk s) (e : s.stack = [Sum.inr h0]) (hm : s.mateW h0 = none) :
    (step Mk Φ ab s).stack = [] ∨
      ∃ h', (step Mk Φ ab s).stack = [Sum.inr h'] ∧ muW Mk (step Mk Φ ab s) < muW Mk s := by
  unfold step; rw [if_neg hst]; simp only [e]
  rcases hb : bestW Mk h0 (s.budW h0) with _ | d0
  · left; simp [applies, hb]
  have hne : s.mateW h0 ≠ some d0 := by simp [hm]
  have hmem := BudgetInv.bestW_mem Mk h0 _ d0 hb
  by_cases hacc : Mk.docRank d0 (some h0) < Mk.docRank d0 (s.mateM d0)
  · have hm0 : s.mateM d0 ≠ some h0 := by
      intro hw; rw [hw] at hacc; omega
    obtain ⟨e1, e2⟩ := applies_inr_acc Mk ab s h0 d0 hb hne hacc hm0
    have hpB : pushB s h0 = [] := by simp [pushB, hm]
    rw [e1, e2, hpB]
    have hX : (((accStW s h0 d0).mateW h0).isSome ||
        (bestW Mk h0 ((accStW s h0 d0).budW h0)).isNone) = true := by simp [accStW]
    rw [if_pos hX]
    have hL : (if ab then pushA s d0 ++ [] else [] ++ pushA s d0) ++ [] = pushA s d0 := by
      cases ab <;> simp
    rw [hL]
    have hlt : muW Mk (accStW s h0 d0) < muW Mk s := by
      unfold muW
      have k1 : ∑ h, ((accStW s h0 d0).budW h).card ≤ ∑ h, (s.budW h).card := by
        apply Finset.sum_le_sum; intro y _
        simp only [accStW]; split_ifs
        · exact Finset.card_erase_le
        · exact le_rfl
      have k2 : ∑ d, Mk.docRank d ((accStW s h0 d0).mateM d) <
          ∑ d, Mk.docRank d (s.mateM d) := by
        apply Finset.sum_lt_sum
        · intro x _; simp only [accStW, hm]
          split_ifs with hx
          · subst hx; exact hacc.le
          · simp_all
          · exact le_rfl
        · exact ⟨d0, Finset.mem_univ _, by simpa [accStW] using hacc⟩
      omega
    unfold pushA
    split
    · left; rfl
    · split_ifs
      · right; exact ⟨_, rfl, hlt⟩
      · left; rfl
  · rw [applies_inr_rej Mk ab s h0 d0 hb hne hacc]
    simp only [hm, Function.update_self, List.nil_append, Option.isSome_none,
      Bool.false_or]
    by_cases hn : bestW Mk h0 ((s.budW h0).erase d0) = none
    · left; simp [hn]
    · right
      refine ⟨h0, by simp [hn], ?_⟩
      unfold muW; dsimp only
      have k1 : ∑ h, (Function.update s.budW h0 ((s.budW h0).erase d0) h).card <
          ∑ h, (s.budW h).card := by
        apply Finset.sum_lt_sum
        · intro y _; rw [Function.update_apply]; split_ifs with hy
          · subst hy; exact Finset.card_erase_le
          · exact le_rfl
        · exact ⟨h0, Finset.mem_univ _, by simpa using Finset.card_erase_lt_of_mem hmem⟩
      omega

lemma endsM (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ord : ℕ → Bool) (n : ℕ) :
    ∀ t d, (run Mk Φ ord t).stack = [Sum.inl d] → muM Mk (run Mk Φ ord t) = n →
      ∃ t', t ≤ t' ∧ ((run Mk Φ ord t').stack = [] ∨ Stopped Mk (run Mk Φ ord t')) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t d e hn
  by_cases hst : Stopped Mk (run Mk Φ ord t)
  · exact ⟨t, le_rfl, Or.inr hst⟩
  have hm : (run Mk Φ ord t).mateM d = none := by
    rcases (inv2_run Mk Φ ord t).2.1 with e' | ⟨d', e', h'⟩ | ⟨h', e', -⟩ <;> rw [e] at e'
    · cases e'
    · simp only [List.cons.injEq, Sum.inl.injEq, and_true] at e'; exact e' ▸ h'
    · simp at e'
  rcases chainM Mk Φ (ord t) _ d hst e hm with h1 | ⟨d', h1, hlt⟩
  · exact ⟨t + 1, Nat.le_succ t, Or.inl h1⟩
  · obtain ⟨t', ht', h⟩ := ih _ (hn ▸ hlt) (t + 1) d' h1 rfl
    exact ⟨t', by omega, h⟩

lemma endsW (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ord : ℕ → Bool) (n : ℕ) :
    ∀ t h, (run Mk Φ ord t).stack = [Sum.inr h] → muW Mk (run Mk Φ ord t) = n →
      ∃ t', t ≤ t' ∧ ((run Mk Φ ord t').stack = [] ∨ Stopped Mk (run Mk Φ ord t')) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t h e hn
  by_cases hst : Stopped Mk (run Mk Φ ord t)
  · exact ⟨t, le_rfl, Or.inr hst⟩
  have hm : (run Mk Φ ord t).mateW h = none := by
    rcases (inv2_run Mk Φ ord t).2.1 with e' | ⟨d', e', -⟩ | ⟨h', e', h'⟩ <;> rw [e] at e'
    · cases e'
    · simp at e'
    · simp only [List.cons.injEq, Sum.inr.injEq, and_true] at e'; exact e' ▸ h'
  rcases chainW Mk Φ (ord t) _ h hst e hm with h1 | ⟨h', h1, hlt⟩
  · exact ⟨t + 1, Nat.le_succ t, Or.inl h1⟩
  · obtain ⟨t', ht', hh⟩ := ih _ (hn ▸ hlt) (t + 1) h' h1 rfl
    exact ⟨t', by omega, hh⟩

end DworczakDACC.Claim2

open RuralHospitals DworczakDACC in
theorem solution {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ord : ℕ → Bool) (t : ℕ) :
    ∃ t', t ≤ t' ∧ ((run Mk Φ ord t').stack = [] ∨ Stopped Mk (run Mk Φ ord t')) := by
  rcases (DworczakDACC.Claim2.inv2_run Mk Φ ord t).2.1 with e | ⟨d, e, -⟩ | ⟨h, e, -⟩
  · exact ⟨t, le_rfl, Or.inl e⟩
  · exact DworczakDACC.Claim2.endsM Mk Φ ord _ t d e rfl
  · exact DworczakDACC.Claim2.endsW Mk Φ ord _ t h e rfl
