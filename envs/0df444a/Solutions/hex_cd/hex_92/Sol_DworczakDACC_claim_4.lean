-- Prove2me | solution 1 for DworczakDACC.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:47:26.436439+00:00
-- url     : https://prove2.me/submissions/b5d82952-54b2-4e92-80a6-a3d1d63fd08c

import Mathlib
import Definitions.hex_c6.hex_cd.Def_RuralHospitals_Market
import Definitions.hex_89.hex_77.Def_DworczakDACC_State
import Definitions.hex_c4.hex_97.Def_DworczakDACC_run
import Definitions.hex_6f.hex_e5.Def_DworczakDACC_IsAdmissible
import Definitions.hex_78.hex_f9.Def_DworczakDACC_IsOutcome

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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


namespace DworczakDACC.Claim4

open RuralHospitals DworczakDACC BudgetInv Finset

variable {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

/-! ### Stability facts -/

structure SC (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) : Prop where
  hW : ∀ d h, μ d = some h ↔ μW h = some d
  irM : ∀ d, Mk.docRank d (μ d) ≤ Mk.docRank d none
  irW : ∀ h, Mk.hospRank h (μW h) ≤ Mk.hospRank h none
  nb : ∀ d h, Mk.docRank d (some h) < Mk.docRank d (μ d) →
    Mk.hospRank h (some d) < Mk.hospRank h none → Mk.hospRank h (μW h) ≤ Mk.hospRank h (some d)

lemma rM_some_lt_none (Mk : Market D H) (d : D) (h : H)
    (hle : Mk.docRank d (some h) ≤ Mk.docRank d none) : Mk.docRank d (some h) < Mk.docRank d none :=
  lt_of_le_of_ne hle (fun e => by simpa using Mk.docRank_injective d e)

lemma rW_some_lt_none (Mk : Market D H) (h : H) (d : D)
    (hle : Mk.hospRank h (some d) ≤ Mk.hospRank h none) : Mk.hospRank h (some d) < Mk.hospRank h none :=
  lt_of_le_of_ne hle (fun e => by simpa using Mk.hospRank_injective h e)

lemma rM_lt_of_le_ne (Mk : Market D H) (d : D) (a b : Option H) (hle : Mk.docRank d a ≤ Mk.docRank d b)
    (hne : a ≠ b) : Mk.docRank d a < Mk.docRank d b :=
  lt_of_le_of_ne hle (fun e => hne (Mk.docRank_injective d e))

lemma rW_lt_of_le_ne (Mk : Market D H) (h : H) (a b : Option D) (hle : Mk.hospRank h a ≤ Mk.hospRank h b)
    (hne : a ≠ b) : Mk.hospRank h a < Mk.hospRank h b :=
  lt_of_le_of_ne hle (fun e => hne (Mk.hospRank_injective h e))

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D}

lemma SC.notAbove (hS : SC Mk μ μW) {d : D} {h : H}
    (h1 : Mk.docRank d (some h) < Mk.docRank d (μ d)) :
    ¬ Mk.hospRank h (some d) < Mk.hospRank h (μW h) := by
  intro h2
  have := hS.nb d h h1 (lt_of_lt_of_le h2 (hS.irW h))
  omega

lemma SC.notAbove' (hS : SC Mk μ μW) {d : D} {h : H}
    (h2 : Mk.hospRank h (some d) < Mk.hospRank h (μW h)) :
    ¬ Mk.docRank d (some h) < Mk.docRank d (μ d) := fun h1 => hS.notAbove h1 h2

lemma SC.nb' (hS : SC Mk μ μW) {d : D} {h : H}
    (h2 : Mk.hospRank h (some d) < Mk.hospRank h (μW h))
    (h3 : Mk.docRank d (some h) < Mk.docRank d none) :
    Mk.docRank d (μ d) ≤ Mk.docRank d (some h) := by
  by_contra hc
  exact hS.notAbove (not_le.mp hc) h2

lemma SC.irM' (hS : SC Mk μ μW) {d : D} {h : H} (e : μ d = some h) :
    Mk.docRank d (some h) < Mk.docRank d none :=
  rM_some_lt_none Mk d h (e ▸ hS.irM d)

lemma SC.irW' (hS : SC Mk μ μW) {d : D} {h : H} (e : μW h = some d) :
    Mk.hospRank h (some d) < Mk.hospRank h none :=
  rW_some_lt_none Mk h d (e ▸ hS.irW h)

end

noncomputable def muW (μ : Assignment D H) (h : H) : Option D :=
  by classical exact if hh : ∃ d, μ d = some h then some (Classical.choose hh) else none

lemma sc_of_stable (Mk : Market D H) (hcap : ∀ h, Mk.capacity h = 1) (μ : Assignment D H)
    (hμ : Mk.IsStable μ) : SC Mk μ (muW μ) := by
  classical
  have hW : ∀ d h, μ d = some h ↔ muW μ h = some d := by
    intro d h
    constructor
    · intro e
      have hh : ∃ d, μ d = some h := ⟨d, e⟩
      have hc := Classical.choose_spec hh
      have huniq : Classical.choose hh = d := by
        have hcard := hμ.1 h
        rw [hcap h] at hcard
        exact Finset.card_le_one.mp hcard _ (by simp [assigned, hc]) _ (by simp [assigned, e])
      unfold muW
      simp only [dif_pos hh]
      rw [huniq]
    · intro e
      unfold muW at e
      split_ifs at e with hh
      · cases e; exact Classical.choose_spec hh
  refine ⟨hW, fun d => hμ.2.1.1 d, ?_, ?_⟩
  · intro h
    rcases hm : muW μ h with _ | d
    · exact le_refl _
    · exact le_of_lt (hμ.2.1.2 d h ((hW d h).2 hm))
  · intro d h h1 h2
    by_contra h3
    apply hμ.2.2 d h
    refine ⟨h1, h2, ?_⟩
    rw [hcap h]
    rcases hm : muW μ h with _ | d'
    · left
      have : assigned μ h = ∅ := by
        ext x; simp only [assigned, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx; rw [(hW x h).1 hx] at hm; cases hm
      rw [this]; simp
    · right
      refine ⟨d', by simp [assigned, (hW d' h).2 hm], ?_⟩
      rw [hm] at h3; omega

/-! ### Best options -/

lemma bestM_le (Mk : Market D H) (d : D) (B : Finset H) :
    ∀ o ∈ insert none (B.image some), Mk.docRank d (bestM Mk d B) ≤ Mk.docRank d o := by
  unfold bestM
  exact Finset.choose_property
    (fun o => ∀ o' ∈ insert none (B.image some), Mk.docRank d o ≤ Mk.docRank d o') _ _

lemma bestW_le (Mk : Market D H) (h : H) (B : Finset D) :
    ∀ o ∈ insert none (B.image some), Mk.hospRank h (bestW Mk h B) ≤ Mk.hospRank h o := by
  unfold bestW
  exact Finset.choose_property
    (fun o => ∀ o' ∈ insert none (B.image some), Mk.hospRank h o ≤ Mk.hospRank h o') _ _

lemma bestM_le_none (Mk : Market D H) (d : D) (B : Finset H) :
    Mk.docRank d (bestM Mk d B) ≤ Mk.docRank d none :=
  bestM_le Mk d B none (Finset.mem_insert_self _ _)

lemma bestW_le_none (Mk : Market D H) (h : H) (B : Finset D) :
    Mk.hospRank h (bestW Mk h B) ≤ Mk.hospRank h none :=
  bestW_le Mk h B none (Finset.mem_insert_self _ _)

lemma bestM_le_mem (Mk : Market D H) (d : D) (B : Finset H) (h : H) (hh : h ∈ B) :
    Mk.docRank d (bestM Mk d B) ≤ Mk.docRank d (some h) :=
  bestM_le Mk d B (some h) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hh))

lemma bestW_le_mem (Mk : Market D H) (h : H) (B : Finset D) (d : D) (hd : d ∈ B) :
    Mk.hospRank h (bestW Mk h B) ≤ Mk.hospRank h (some d) :=
  bestW_le Mk h B (some d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))

/-! ### The invariant -/

structure J (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (s : State D H) : Prop where
  inv : Inv s
  bud : ∀ d h, μ d = some h → h ∈ s.budM d ∧ d ∈ s.budW h
  appW : ∀ d h, d ∈ s.appW h → Mk.docRank d (some h) ≤ Mk.docRank d (μ d)
  appM : ∀ d h, h ∈ s.appM d → Mk.hospRank h (some d) ≤ Mk.hospRank h (μW h)
  acc : ∀ d h, s.mateM d = some h →
    Mk.docRank d (some h) < Mk.docRank d none ∧ Mk.hospRank h (some d) < Mk.hospRank h none
  bad : ∀ d h, s.mateM d = some h → μ d ≠ some h →
    (Mk.docRank d (some h) < Mk.docRank d (μ d) ∧ Mk.hospRank h (μW h) < Mk.hospRank h (some d)) ∨
    (Mk.hospRank h (some d) < Mk.hospRank h (μW h) ∧ Mk.docRank d (μ d) < Mk.docRank d (some h))
  one : ∀ d h d' h', s.mateM d = some h → μ d ≠ some h → s.mateM d' = some h' → μ d' ≠ some h' →
    d = d'

def NoBad (μ : Assignment D H) (s : State D H) : Prop := ∀ d h, s.mateM d = some h → μ d = some h

def GoodM (Mk : Market D H) (μ : Assignment D H) (s : State D H) (d : D) : Prop :=
  Mk.docRank d (bestM Mk d (s.budM d)) < Mk.docRank d (s.mateM d) ∧
  ((s.mateM d = none ∧ NoBad μ s) ∨
   (∃ l, s.mateM d = some l ∧ μ d ≠ some l ∧ Mk.docRank d (μ d) < Mk.docRank d (some l)) ∨
   (NoBad μ s ∧ ∀ h, bestM Mk d (s.budM d) = some h →
      Mk.hospRank h (s.mateW h) ≤ Mk.hospRank h (some d)))

def GoodW (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (s : State D H) (h : H) :
    Prop :=
  Mk.hospRank h (bestW Mk h (s.budW h)) < Mk.hospRank h (s.mateW h) ∧
  ((s.mateW h = none ∧ NoBad μ s) ∨
   (∃ l, s.mateW h = some l ∧ μW h ≠ some l ∧ Mk.hospRank h (μW h) < Mk.hospRank h (some l)) ∨
   (NoBad μ s ∧ ∀ d, bestW Mk h (s.budW h) = some d →
      Mk.docRank d (s.mateM d) ≤ Mk.docRank d (some h)))

def Good (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (s : State D H) :
    D ⊕ H → Prop
  | Sum.inl d => GoodM Mk μ s d
  | Sum.inr h => GoodW Mk μ μW s h

/-! ### The measure -/

def cM (Mk : Market D H) (μ : Assignment D H) (s : State D H) (d : D) : Finset H :=
  (s.budM d).filter (fun h => Mk.docRank d (some h) < Mk.docRank d (μ d))

def cW (Mk : Market D H) (μW : H → Option D) (s : State D H) (h : H) : Finset D :=
  (s.budW h).filter (fun d => Mk.hospRank h (some d) < Mk.hospRank h (μW h))

def cnt (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (s : State D H) : ℕ :=
  ∑ d, (cM Mk μ s d).card + ∑ h, (cW Mk μW s h).card

noncomputable def fl (μ : Assignment D H) (s : State D H) : ℕ :=
  by classical exact if NoBad μ s then 1 else 0

def ub (μ : Assignment D H) (s : State D H) : ℕ :=
  (univ.filter (fun d => s.mateM d ≠ μ d)).card

noncomputable def meas (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (s : State D H) :
    ℕ :=
  (2 * Fintype.card D + 2) * cnt Mk μ μW s + (Fintype.card D + 1) * fl μ s + ub μ s

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D} {s s' : State D H}

lemma cnt_le (h1 : ∀ d, cM Mk μ s' d ⊆ cM Mk μ s d) (h2 : ∀ h, cW Mk μW s' h ⊆ cW Mk μW s h) :
    cnt Mk μ μW s' ≤ cnt Mk μ μW s :=
  add_le_add (sum_le_sum fun d _ => card_le_card (h1 d)) (sum_le_sum fun h _ => card_le_card (h2 h))

lemma cnt_ltM (h1 : ∀ d, cM Mk μ s' d ⊆ cM Mk μ s d) (h2 : ∀ h, cW Mk μW s' h ⊆ cW Mk μW s h)
    (d0 : D) (h3 : cM Mk μ s' d0 ⊂ cM Mk μ s d0) : cnt Mk μ μW s' < cnt Mk μ μW s :=
  add_lt_add_of_lt_of_le
    (sum_lt_sum (fun d _ => card_le_card (h1 d)) ⟨d0, mem_univ _, card_lt_card h3⟩)
    (sum_le_sum fun h _ => card_le_card (h2 h))

lemma cnt_ltW (h1 : ∀ d, cM Mk μ s' d ⊆ cM Mk μ s d) (h2 : ∀ h, cW Mk μW s' h ⊆ cW Mk μW s h)
    (h0 : H) (h3 : cW Mk μW s' h0 ⊂ cW Mk μW s h0) : cnt Mk μ μW s' < cnt Mk μ μW s :=
  add_lt_add_of_le_of_lt (sum_le_sum fun d _ => card_le_card (h1 d))
    (sum_lt_sum (fun h _ => card_le_card (h2 h)) ⟨h0, mem_univ _, card_lt_card h3⟩)

lemma fl_le (s : State D H) : fl μ s ≤ 1 := by unfold fl; split_ifs <;> omega

lemma ub_le (s : State D H) : ub μ s ≤ Fintype.card D := card_filter_le _ _

lemma meas_lt1 (hc : cnt Mk μ μW s' < cnt Mk μ μW s) : meas Mk μ μW s' < meas Mk μ μW s := by
  unfold meas
  have a := fl_le (μ := μ) s'
  have b := ub_le (μ := μ) s'
  have c : (2 * Fintype.card D + 2) * (cnt Mk μ μW s' + 1) ≤ (2 * Fintype.card D + 2) * cnt Mk μ μW s :=
    Nat.mul_le_mul_left _ hc
  nlinarith

lemma meas_lt2 (hc : cnt Mk μ μW s' ≤ cnt Mk μ μW s) (hf : NoBad μ s) (hf' : ¬ NoBad μ s') :
    meas Mk μ μW s' < meas Mk μ μW s := by
  unfold meas fl
  have b := ub_le (μ := μ) s'
  have c : (2 * Fintype.card D + 2) * cnt Mk μ μW s' ≤ (2 * Fintype.card D + 2) * cnt Mk μ μW s :=
    Nat.mul_le_mul_left _ hc
  simp only [hf, hf', if_true, if_false]
  nlinarith

lemma meas_lt3 (hc : cnt Mk μ μW s' ≤ cnt Mk μ μW s) (hf : NoBad μ s) (hf' : NoBad μ s')
    (hu : ub μ s' < ub μ s) : meas Mk μ μW s' < meas Mk μ μW s := by
  unfold meas fl
  have c : (2 * Fintype.card D + 2) * cnt Mk μ μW s' ≤ (2 * Fintype.card D + 2) * cnt Mk μ μW s :=
    Nat.mul_le_mul_left _ hc
  simp only [hf, hf', if_true]
  omega

end

/-! ### Explicit effect of one application -/

def rejM (s : State D H) (d : D) (h : H) : State D H :=
  { s with appW := Function.update s.appW h (insert d (s.appW h))
           budW := Function.update s.budW h (insert d (s.budW h))
           budM := Function.update s.budM d ((s.budM d).erase h) }

def acc0M (s : State D H) (d : D) (h : H) : State D H :=
  { s with appW := Function.update s.appW h (insert d (s.appW h))
           budW := Function.update s.budW h (insert d (s.budW h))
           mateM := Function.update s.mateM d (some h)
           mateW := Function.update s.mateW h (some d) }

def acc1M (s : State D H) (d : D) (h l : H) : State D H :=
  { s with appW := Function.update s.appW h (insert d (s.appW h))
           budW := Function.update (Function.update s.budW h (insert d (s.budW h))) l
             ((s.budW l).erase d)
           mateM := Function.update s.mateM d (some h)
           mateW := Function.update (Function.update s.mateW l none) h (some d) }

def rejW (s : State D H) (h : H) (d : D) : State D H :=
  { s with appM := Function.update s.appM d (insert h (s.appM d))
           budM := Function.update s.budM d (insert h (s.budM d))
           budW := Function.update s.budW h ((s.budW h).erase d) }

def acc0W (s : State D H) (h : H) (d : D) : State D H :=
  { s with appM := Function.update s.appM d (insert h (s.appM d))
           budM := Function.update s.budM d (insert h (s.budM d))
           mateM := Function.update s.mateM d (some h)
           mateW := Function.update s.mateW h (some d) }

def acc1W (s : State D H) (h : H) (d l : D) : State D H :=
  { s with appM := Function.update s.appM d (insert h (s.appM d))
           budM := Function.update (Function.update s.budM d (insert h (s.budM d))) l
             ((s.budM l).erase h)
           mateM := Function.update (Function.update s.mateM l none) d (some h)
           mateW := Function.update s.mateW h (some d) }

section
variable (Mk : Market D H) (ab : Bool) (s : State D H)

lemma applies_rejM (d : D) (h : H) (hb : bestM Mk d (s.budM d) = some h) (hne : s.mateM d ≠ some h)
    (hr : ¬ Mk.hospRank h (some d) < Mk.hospRank h (s.mateW h)) :
    applies Mk ab (Sum.inl d) s = (rejM s d h, []) := by
  simp [applies, hb, hne, hr, rejM]

lemma applies_acc0M (d : D) (h : H) (hb : bestM Mk d (s.budM d) = some h)
    (hne : s.mateM d ≠ some h) (hw : s.mateW h = none)
    (ha : Mk.hospRank h (some d) < Mk.hospRank h none) (hm : s.mateM d = none) :
    applies Mk ab (Sum.inl d) s = (acc0M s d h, []) := by
  cases ab <;> simp [applies, hb, hne, hw, ha, hm, acc0M]

lemma applies_acc1M (d : D) (h l : H) (hb : bestM Mk d (s.budM d) = some h)
    (hne : s.mateM d ≠ some h) (hw : s.mateW h = none)
    (ha : Mk.hospRank h (some d) < Mk.hospRank h none) (hm : s.mateM d = some l) (hl : l ≠ h)
    (hap : d ∉ s.appW l) :
    applies Mk ab (Sum.inl d) s = (acc1M s d h l, []) := by
  cases ab <;> simp [applies, hb, hne, hw, ha, hm, hl, hap, Ne.symm hl, acc1M]

lemma applies_rejW (h : H) (d : D) (hb : bestW Mk h (s.budW h) = some d) (hne : s.mateW h ≠ some d)
    (hr : ¬ Mk.docRank d (some h) < Mk.docRank d (s.mateM d)) :
    applies Mk ab (Sum.inr h) s = (rejW s h d, []) := by
  simp [applies, hb, hne, hr, rejW]

lemma applies_acc0W (h : H) (d : D) (hb : bestW Mk h (s.budW h) = some d)
    (hne : s.mateW h ≠ some d) (hm : s.mateM d = none)
    (ha : Mk.docRank d (some h) < Mk.docRank d none) (hw : s.mateW h = none) :
    applies Mk ab (Sum.inr h) s = (acc0W s h d, []) := by
  cases ab <;> simp [applies, hb, hne, hw, ha, hm, acc0W]

lemma applies_acc1W (h : H) (d l : D) (hb : bestW Mk h (s.budW h) = some d)
    (hne : s.mateW h ≠ some d) (hm : s.mateM d = none)
    (ha : Mk.docRank d (some h) < Mk.docRank d none) (hw : s.mateW h = some l) (hl : l ≠ d)
    (hap : h ∉ s.appM l) :
    applies Mk ab (Sum.inr h) s = (acc1W s h d l, []) := by
  cases ab <;> simp [applies, hb, hne, hw, ha, hm, hl, hap, Ne.symm hl, acc1W]

end

/-! ### Man applies -/

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D} {s : State D H}

lemma J_rejM (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {d : D} {h : H} (hI : Inv (rejM s d h))
    (hmu : μ d ≠ some h) (hle : Mk.docRank d (some h) ≤ Mk.docRank d (μ d)) :
    J Mk μ μW (rejM s d h) where
  inv := hI
  bud := by
    intro x y e
    obtain ⟨a, b⟩ := hJ.bud x y e
    simp only [rejM, Function.update_apply]
    constructor
    · split_ifs with hx
      · subst hx
        refine Finset.mem_erase.2 ⟨?_, a⟩
        rintro rfl; exact hmu e
      · exact a
    · split_ifs <;> simp_all
  appW := by
    intro x y e
    simp only [rejM, Function.update_apply] at e
    split_ifs at e with hy
    · subst hy
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hle
      · exact hJ.appW x _ e
    · exact hJ.appW x y e
  appM := hJ.appM
  acc := hJ.acc
  bad := hJ.bad
  one := hJ.one

lemma J_acc0M (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {d : D} {h : H} (hI : Inv (acc0M s d h))
    (hnb : NoBad μ s) (hle : Mk.docRank d (some h) ≤ Mk.docRank d (μ d))
    (hd : Mk.docRank d (some h) < Mk.docRank d none)
    (ha : Mk.hospRank h (some d) < Mk.hospRank h none) :
    J Mk μ μW (acc0M s d h) where
  inv := hI
  bud := by
    intro x y e
    obtain ⟨a, b⟩ := hJ.bud x y e
    simp only [acc0M, Function.update_apply]
    exact ⟨a, by split_ifs <;> simp_all⟩
  appW := by
    intro x y e
    simp only [acc0M, Function.update_apply] at e
    split_ifs at e with hy
    · subst hy
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hle
      · exact hJ.appW x _ e
    · exact hJ.appW x y e
  appM := hJ.appM
  acc := by
    intro x y e
    simp only [acc0M, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx; cases e; exact ⟨hd, ha⟩
    · exact hJ.acc x y e
  bad := by
    intro x y e hn
    simp only [acc0M, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx; cases e
      left
      refine ⟨rM_lt_of_le_ne Mk x _ _ hle (Ne.symm hn), ?_⟩
      refine rW_lt_of_le_ne Mk _ _ _
        (not_lt.1 (hS.notAbove (rM_lt_of_le_ne Mk x _ _ hle (Ne.symm hn)))) ?_
      intro e2; exact hn ((hS.hW x _).2 e2)
    · exact absurd (hnb x y e) hn
  one := by
    intro x y x' y' e hn e' hn'
    simp only [acc0M, Function.update_apply] at e e'
    split_ifs at e e' with hx hx'
    · rw [hx, hx']
    · exact absurd (hnb x' y' e') hn'
    · exact absurd (hnb x y e) hn
    · exact absurd (hnb x y e) hn

lemma J_acc1M (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {d : D} {h l : H} (hI : Inv (acc1M s d h l))
    (hm : s.mateM d = some l) (hml : μ d ≠ some l) (hle : Mk.docRank d (some h) ≤ Mk.docRank d (μ d))
    (hd : Mk.docRank d (some h) < Mk.docRank d none)
    (ha : Mk.hospRank h (some d) < Mk.hospRank h none) :
    J Mk μ μW (acc1M s d h l) where
  inv := hI
  bud := by
    intro x y e
    obtain ⟨a, b⟩ := hJ.bud x y e
    simp only [acc1M, Function.update_apply]
    refine ⟨a, ?_⟩
    split_ifs with h1 h2
    · subst h1
      refine Finset.mem_erase.2 ⟨?_, b⟩
      rintro rfl; exact hml e
    · subst h2; simp [b]
    · exact b
  appW := by
    intro x y e
    simp only [acc1M, Function.update_apply] at e
    split_ifs at e with hy
    · subst hy
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hle
      · exact hJ.appW x _ e
    · exact hJ.appW x y e
  appM := hJ.appM
  acc := by
    intro x y e
    simp only [acc1M, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx; cases e; exact ⟨hd, ha⟩
    · exact hJ.acc x y e
  bad := by
    intro x y e hn
    simp only [acc1M, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx; cases e
      left
      refine ⟨rM_lt_of_le_ne Mk x _ _ hle (Ne.symm hn), ?_⟩
      refine rW_lt_of_le_ne Mk _ _ _
        (not_lt.1 (hS.notAbove (rM_lt_of_le_ne Mk x _ _ hle (Ne.symm hn)))) ?_
      intro e2; exact hn ((hS.hW x _).2 e2)
    · exact absurd (hJ.one x y d l e hn hm hml) hx
  one := by
    intro x y x' y' e hn e' hn'
    simp only [acc1M, Function.update_apply] at e e'
    split_ifs at e e' with hx hx'
    · rw [hx, hx']
    · exact absurd (hJ.one x' y' d l e' hn' hm hml) hx'
    · exact absurd (hJ.one x y d l e hn hm hml) hx
    · exact absurd (hJ.one x y d l e hn hm hml) hx

end

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D} {s : State D H}

lemma stepM (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {d : D} (hG : GoodM Mk μ s d) (ab : Bool) :
    (applies Mk ab (Sum.inl d) s).2 = [] ∧
      (applies Mk ab (Sum.inl d) s).1 = (applies Mk true (Sum.inl d) s).1 ∧
      J Mk μ μW (applies Mk true (Sum.inl d) s).1 ∧
      meas Mk μ μW (applies Mk true (Sum.inl d) s).1 < meas Mk μ μW s := by
  obtain ⟨hU, hcase⟩ := hG
  obtain ⟨h, hb⟩ : ∃ h, bestM Mk d (s.budM d) = some h := by
    rcases hb : bestM Mk d (s.budM d) with _ | h
    · exfalso
      rw [hb] at hU
      rcases hm : s.mateM d with _ | l
      · rw [hm] at hU; exact lt_irrefl _ hU
      · rw [hm] at hU; have := (hJ.acc d l hm).1; omega
    · exact ⟨h, rfl⟩
  have hmem := bestM_mem Mk d _ h hb
  have hle : Mk.docRank d (some h) ≤ Mk.docRank d (μ d) := by
    have := bestM_le Mk d (s.budM d) (μ d) (by
      rcases e : μ d with _ | h'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hJ.bud d h' e).1))
    rwa [hb] at this
  have hd : Mk.docRank d (some h) < Mk.docRank d none :=
    rM_some_lt_none Mk d h (hb ▸ bestM_le_none Mk d (s.budM d))
  have hne : s.mateM d ≠ some h := by
    intro e; rw [hb, e] at hU; exact lt_irrefl _ hU
  have noBadAtH : ∀ d', s.mateW h = some d' → μ d' = some h := by
    intro d' e
    have e' := ((hJ.inv d' h).2.2).2 e
    by_contra hn
    rcases hcase with ⟨_, hnb⟩ | ⟨l, hm, hml, _⟩ | ⟨hnb, _⟩
    · exact hn (hnb d' h e')
    · have := hJ.one d' h d l e' hn hm hml
      subst this; exact hne e'
    · exact hn (hnb d' h e')
  by_cases hacc : Mk.hospRank h (some d) < Mk.hospRank h (s.mateW h)
  · have hw : s.mateW h = none := by
      rcases e : s.mateW h with _ | d'
      · rfl
      exfalso
      have hW' := (hS.hW d' h).1 (noBadAtH d' e)
      rw [e] at hacc
      have hdd : d ≠ d' := by rintro rfl; exact hne (((hJ.inv d h).2.2).2 e)
      have hmu : μ d ≠ some h := fun e2 => hdd (by
        have := (hS.hW d h).1 e2; rw [hW'] at this; exact (Option.some_injective _ this).symm)
      exact hS.notAbove (rM_lt_of_le_ne Mk d _ _ hle (Ne.symm hmu)) (hW' ▸ hacc)
    rw [hw] at hacc
    have hnc : ¬ Mk.hospRank h (some d) < Mk.hospRank h (μW h) := by
      by_cases hmu : μ d = some h
      · rw [(hS.hW d h).1 hmu]; exact lt_irrefl _
      · exact hS.notAbove (rM_lt_of_le_ne Mk d _ _ hle (Ne.symm hmu))
    rcases hcase with ⟨hm, hnb⟩ | ⟨l, hm, hml, hlt⟩ | ⟨hnb, hrej⟩
    · rw [applies_acc0M Mk ab s d h hb hne hw hacc hm, applies_acc0M Mk true s d h hb hne hw hacc hm]
      have hI : Inv (acc0M s d h) := by
        have := inv_applies Mk true (Sum.inl d) s hJ.inv
        rwa [applies_acc0M Mk true s d h hb hne hw hacc hm] at this
      refine ⟨rfl, rfl, J_acc0M hS hJ hI hnb hle hd hacc, ?_⟩
      have hcM : ∀ x, cM Mk μ (acc0M s d h) x ⊆ cM Mk μ s x := fun x => subset_refl _
      have hcW : ∀ y, cW Mk μW (acc0M s d h) y ⊆ cW Mk μW s y := by
        intro y x hx
        simp only [cW, acc0M, Finset.mem_filter, Function.update_apply] at hx ⊢
        split_ifs at hx with hy
        · subst hy
          obtain ⟨h1, h2⟩ := hx
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · exact absurd h2 hnc
          · exact ⟨h1, h2⟩
        · exact hx
      by_cases hmu : μ d = some h
      · refine meas_lt3 (cnt_le hcM hcW) hnb ?_ ?_
        · intro x y e
          simp only [acc0M, Function.update_apply] at e
          split_ifs at e with hx
          · subst hx; cases e; exact hmu
          · exact hnb x y e
        · unfold ub
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨d, by simp [hm, hmu], ?_⟩
            intro hx; rw [Finset.mem_filter] at hx; exact hx.2 (by simp [acc0M, hmu])
          · intro x hx
            simp only [acc0M, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.update_apply] at hx ⊢
            split_ifs at hx with h1
            · subst h1; exact absurd hmu.symm hx
            · exact hx
      · refine meas_lt2 (cnt_le hcM hcW) hnb ?_
        intro hnb'
        exact hmu (hnb' d h (by simp [acc0M]))
    · have hl : l ≠ h := fun e => hne (e ▸ hm)
      have hlw : Mk.hospRank l (some d) < Mk.hospRank l (μW l) := by
        rcases hJ.bad d l hm hml with ⟨a, _⟩ | ⟨a, _⟩
        · omega
        · exact a
      have hap : d ∉ s.appW l := fun e => by have := hJ.appW d l e; omega
      rw [applies_acc1M Mk ab s d h l hb hne hw hacc hm hl hap,
        applies_acc1M Mk true s d h l hb hne hw hacc hm hl hap]
      have hI : Inv (acc1M s d h l) := by
        have := inv_applies Mk true (Sum.inl d) s hJ.inv
        rwa [applies_acc1M Mk true s d h l hb hne hw hacc hm hl hap] at this
      refine ⟨rfl, rfl, J_acc1M hS hJ hI hm hml hle hd hacc, ?_⟩
      have hcM : ∀ x, cM Mk μ (acc1M s d h l) x ⊆ cM Mk μ s x := fun x => subset_refl _
      have hcW : ∀ y, cW Mk μW (acc1M s d h l) y ⊆ cW Mk μW s y := by
        intro y x hx
        simp only [cW, acc1M, Finset.mem_filter, Function.update_apply] at hx ⊢
        split_ifs at hx with hy hy'
        · subst hy
          exact ⟨(Finset.mem_erase.1 hx.1).2, hx.2⟩
        · subst hy'
          obtain ⟨h1, h2⟩ := hx
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · exact absurd h2 hnc
          · exact ⟨h1, h2⟩
        · exact hx
      refine meas_lt1 (cnt_ltW hcM hcW l ?_)
      rw [Finset.ssubset_iff_of_subset (hcW l)]
      refine ⟨d, ?_, ?_⟩
      · simp only [cW, Finset.mem_filter]
        exact ⟨((hJ.inv d l).2.1 hm).2, hlw⟩
      · simp [cW, acc1M]
    · exfalso
      have := hrej h hb
      rw [hw] at this
      omega
  · have hmu : μ d ≠ some h := by
      intro e
      apply hacc
      rcases e2 : s.mateW h with _ | d'
      · exact hS.irW' ((hS.hW d h).1 e)
      · exfalso
        have h1 := (hS.hW d h).1 e
        have h2 := (hS.hW d' h).1 (noBadAtH d' e2)
        rw [h1] at h2
        cases h2
        exact hne (((hJ.inv d h).2.2).2 e2)
    have hlt := rM_lt_of_le_ne Mk d _ _ hle (Ne.symm hmu)
    rw [applies_rejM Mk ab s d h hb hne hacc, applies_rejM Mk true s d h hb hne hacc]
    have hI : Inv (rejM s d h) := by
      have := inv_applies Mk true (Sum.inl d) s hJ.inv
      rwa [applies_rejM Mk true s d h hb hne hacc] at this
    refine ⟨rfl, rfl, J_rejM hS hJ hI hmu hle, ?_⟩
    have hcM : ∀ x, cM Mk μ (rejM s d h) x ⊆ cM Mk μ s x := by
      intro x y hy
      simp only [cM, rejM, Finset.mem_filter, Function.update_apply] at hy ⊢
      split_ifs at hy with hx
      · subst hx; exact ⟨(Finset.mem_erase.1 hy.1).2, hy.2⟩
      · exact hy
    have hcW : ∀ y, cW Mk μW (rejM s d h) y ⊆ cW Mk μW s y := by
      intro y x hx
      simp only [cW, rejM, Finset.mem_filter, Function.update_apply] at hx ⊢
      split_ifs at hx with hy
      · subst hy
        obtain ⟨h1, h2⟩ := hx
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd h2 (hS.notAbove hlt)
        · exact ⟨h1, h2⟩
      · exact hx
    refine meas_lt1 (cnt_ltM hcM hcW d ?_)
    rw [Finset.ssubset_iff_of_subset (hcM d)]
    exact ⟨h, by simp [cM, hmem, hlt], by simp [cM, rejM]⟩

end

/-! ### Woman applies -/

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D} {s : State D H}

lemma J_rejW (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {h : H} {d : D} (hI : Inv (rejW s h d))
    (hmu : μW h ≠ some d) (hle : Mk.hospRank h (some d) ≤ Mk.hospRank h (μW h)) :
    J Mk μ μW (rejW s h d) where
  inv := hI
  bud := by
    intro x y e
    obtain ⟨a, b⟩ := hJ.bud x y e
    simp only [rejW, Function.update_apply]
    constructor
    · split_ifs <;> simp_all
    · split_ifs with hy
      · subst hy
        refine Finset.mem_erase.2 ⟨?_, b⟩
        rintro rfl; exact hmu ((hS.hW _ _).1 e)
      · exact b
  appW := hJ.appW
  appM := by
    intro x y e
    simp only [rejW, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hle
      · exact hJ.appM _ y e
    · exact hJ.appM x y e
  acc := hJ.acc
  bad := hJ.bad
  one := hJ.one

lemma J_acc0W (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {h : H} {d : D} (hI : Inv (acc0W s h d))
    (hnb : NoBad μ s) (hle : Mk.hospRank h (some d) ≤ Mk.hospRank h (μW h))
    (hd : Mk.docRank d (some h) < Mk.docRank d none)
    (ha : Mk.hospRank h (some d) < Mk.hospRank h none) :
    J Mk μ μW (acc0W s h d) where
  inv := hI
  bud := by
    intro x y e
    obtain ⟨a, b⟩ := hJ.bud x y e
    simp only [acc0W, Function.update_apply]
    exact ⟨by split_ifs <;> simp_all, b⟩
  appW := hJ.appW
  appM := by
    intro x y e
    simp only [acc0W, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hle
      · exact hJ.appM _ y e
    · exact hJ.appM x y e
  acc := by
    intro x y e
    simp only [acc0W, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx; cases e; exact ⟨hd, ha⟩
    · exact hJ.acc x y e
  bad := by
    intro x y e hn
    simp only [acc0W, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx; cases e
      right
      have hn' : μW h ≠ some x := fun e2 => hn ((hS.hW x h).2 e2)
      have h1 := rW_lt_of_le_ne Mk h _ _ hle (Ne.symm hn')
      exact ⟨h1, rM_lt_of_le_ne Mk x _ _ (not_lt.1 (hS.notAbove' h1)) hn⟩
    · exact absurd (hnb x y e) hn
  one := by
    intro x y x' y' e hn e' hn'
    simp only [acc0W, Function.update_apply] at e e'
    split_ifs at e e' with hx hx'
    · rw [hx, hx']
    · exact absurd (hnb x' y' e') hn'
    · exact absurd (hnb x y e) hn
    · exact absurd (hnb x y e) hn

lemma J_acc1W (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {h : H} {d l : D} (hI : Inv (acc1W s h d l))
    (hm : s.mateM l = some h) (hml : μ l ≠ some h) (hld : l ≠ d)
    (hle : Mk.hospRank h (some d) ≤ Mk.hospRank h (μW h))
    (hd : Mk.docRank d (some h) < Mk.docRank d none)
    (ha : Mk.hospRank h (some d) < Mk.hospRank h none) :
    J Mk μ μW (acc1W s h d l) where
  inv := hI
  bud := by
    intro x y e
    obtain ⟨a, b⟩ := hJ.bud x y e
    simp only [acc1W, Function.update_apply]
    refine ⟨?_, b⟩
    split_ifs with h1 h2
    · subst h1
      refine Finset.mem_erase.2 ⟨?_, a⟩
      rintro rfl; exact hml e
    · subst h2; simp [a]
    · exact a
  appW := hJ.appW
  appM := by
    intro x y e
    simp only [acc1W, Function.update_apply] at e
    split_ifs at e with hx
    · subst hx
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hle
      · exact hJ.appM _ y e
    · exact hJ.appM x y e
  acc := by
    intro x y e
    by_cases hx : x = d
    · subst hx
      simp only [acc1W, Function.update_self] at e
      cases e; exact ⟨hd, ha⟩
    simp only [acc1W, Function.update_of_ne hx] at e
    by_cases hx' : x = l
    · subst hx'; simp at e
    rw [Function.update_of_ne hx'] at e
    exact hJ.acc x y e
  bad := by
    intro x y e hn
    by_cases hx : x = d
    · subst hx
      simp only [acc1W, Function.update_self] at e
      cases e
      right
      have hn' : μW h ≠ some x := fun e2 => hn ((hS.hW x h).2 e2)
      have h1 := rW_lt_of_le_ne Mk h _ _ hle (Ne.symm hn')
      exact ⟨h1, rM_lt_of_le_ne Mk x _ _ (not_lt.1 (hS.notAbove' h1)) hn⟩
    simp only [acc1W, Function.update_of_ne hx] at e
    by_cases hx' : x = l
    · subst hx'; simp at e
    rw [Function.update_of_ne hx'] at e
    exact absurd (hJ.one x y l h e hn hm hml) hx'
  one := by
    have key : ∀ z w, (acc1W s h d l).mateM z = some w → μ z ≠ some w → z = d := by
      intro z w e hn
      by_cases hz : z = d
      · exact hz
      simp only [acc1W, Function.update_of_ne hz] at e
      by_cases hz' : z = l
      · subst hz'; simp at e
      rw [Function.update_of_ne hz'] at e
      exact absurd (hJ.one z w l h e hn hm hml) hz'
    intro x y x' y' e hn e' hn'
    rw [key x y e hn, key x' y' e' hn']
end

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D} {s : State D H}

lemma stepW (hS : SC Mk μ μW) (hJ : J Mk μ μW s) {h : H} (hG : GoodW Mk μ μW s h) (ab : Bool) :
    (applies Mk ab (Sum.inr h) s).2 = [] ∧
      (applies Mk ab (Sum.inr h) s).1 = (applies Mk true (Sum.inr h) s).1 ∧
      J Mk μ μW (applies Mk true (Sum.inr h) s).1 ∧
      meas Mk μ μW (applies Mk true (Sum.inr h) s).1 < meas Mk μ μW s := by
  obtain ⟨hU, hcase⟩ := hG
  obtain ⟨d, hb⟩ : ∃ d, bestW Mk h (s.budW h) = some d := by
    rcases hb : bestW Mk h (s.budW h) with _ | d
    · exfalso
      rw [hb] at hU
      rcases hm : s.mateW h with _ | l
      · rw [hm] at hU; exact lt_irrefl _ hU
      · rw [hm] at hU; have := (hJ.acc l h (((hJ.inv l h).2.2).2 hm)).2; omega
    · exact ⟨d, rfl⟩
  have hmem := bestW_mem Mk h _ d hb
  have hle : Mk.hospRank h (some d) ≤ Mk.hospRank h (μW h) := by
    have := bestW_le Mk h (s.budW h) (μW h) (by
      rcases e : μW h with _ | d'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (hJ.bud d' h ((hS.hW d' h).2 e)).2))
    rwa [hb] at this
  have hd : Mk.hospRank h (some d) < Mk.hospRank h none :=
    rW_some_lt_none Mk h d (hb ▸ bestW_le_none Mk h (s.budW h))
  have hne : s.mateW h ≠ some d := by
    intro e; rw [hb, e] at hU; exact lt_irrefl _ hU
  have hne' : s.mateM d ≠ some h := fun e => hne (((hJ.inv d h).2.2).1 e)
  have noBadAtD : ∀ h', s.mateM d = some h' → μ d = some h' := by
    intro h' e
    by_contra hn
    rcases hcase with ⟨_, hnb⟩ | ⟨l, hm, hml, _⟩ | ⟨hnb, _⟩
    · exact hn (hnb d h' e)
    · have ml := ((hJ.inv l h).2.2).2 hm
      have hml' : μ l ≠ some h := fun e2 => hml ((hS.hW l h).1 e2)
      have := hJ.one d h' l h e hn ml hml'
      subst this
      rw [ml] at e; cases e; exact hne' ml
    · exact hn (hnb d h' e)
  by_cases hacc : Mk.docRank d (some h) < Mk.docRank d (s.mateM d)
  · have hm0 : s.mateM d = none := by
      rcases e : s.mateM d with _ | h'
      · rfl
      exfalso
      have hμ := noBadAtD h' e
      rw [e, ← hμ] at hacc
      have hhh : h ≠ h' := by rintro rfl; exact hne' e
      have hmu : μW h ≠ some d := fun e2 => hhh (by
        have := (hS.hW d h).2 e2; rw [hμ] at this; exact (Option.some_injective _ this).symm)
      exact hS.notAbove' (rW_lt_of_le_ne Mk h _ _ hle (Ne.symm hmu)) hacc
    rw [hm0] at hacc
    have hnc : ¬ Mk.docRank d (some h) < Mk.docRank d (μ d) := by
      by_cases hmu : μ d = some h
      · rw [hmu]; exact lt_irrefl _
      · exact hS.notAbove' (rW_lt_of_le_ne Mk h _ _ hle
          (Ne.symm (fun e2 => hmu ((hS.hW d h).2 e2))))
    rcases hcase with ⟨hw, hnb⟩ | ⟨l, hw, hml, hlt⟩ | ⟨hnb, hrej⟩
    · rw [applies_acc0W Mk ab s h d hb hne hm0 hacc hw, applies_acc0W Mk true s h d hb hne hm0 hacc hw]
      have hI : Inv (acc0W s h d) := by
        have := inv_applies Mk true (Sum.inr h) s hJ.inv
        rwa [applies_acc0W Mk true s h d hb hne hm0 hacc hw] at this
      refine ⟨rfl, rfl, J_acc0W hS hJ hI hnb hle hacc hd, ?_⟩
      have hcW : ∀ y, cW Mk μW (acc0W s h d) y ⊆ cW Mk μW s y := fun y => subset_refl _
      have hcM : ∀ x, cM Mk μ (acc0W s h d) x ⊆ cM Mk μ s x := by
        intro x y hy
        simp only [cM, acc0W, Finset.mem_filter, Function.update_apply] at hy ⊢
        split_ifs at hy with hx
        · subst hx
          obtain ⟨h1, h2⟩ := hy
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · exact absurd h2 hnc
          · exact ⟨h1, h2⟩
        · exact hy
      by_cases hmu : μ d = some h
      · refine meas_lt3 (cnt_le hcM hcW) hnb ?_ ?_
        · intro x y e
          simp only [acc0W, Function.update_apply] at e
          split_ifs at e with hx
          · subst hx; cases e; exact hmu
          · exact hnb x y e
        · unfold ub
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨d, by simp [hm0, hmu], ?_⟩
            intro hx; rw [Finset.mem_filter] at hx; exact hx.2 (by simp [acc0W, hmu])
          · intro x hx
            simp only [acc0W, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.update_apply] at hx ⊢
            split_ifs at hx with h1
            · subst h1; exact absurd hmu.symm hx
            · exact hx
      · refine meas_lt2 (cnt_le hcM hcW) hnb ?_
        intro hnb'
        exact hmu (hnb' d h (by simp [acc0W]))
    · have ml := ((hJ.inv l h).2.2).2 hw
      have hml' : μ l ≠ some h := fun e2 => hml ((hS.hW l h).1 e2)
      have hl : l ≠ d := fun e => hne (e ▸ hw)
      have hlm : Mk.docRank l (some h) < Mk.docRank l (μ l) := by
        rcases hJ.bad l h ml hml' with ⟨a, _⟩ | ⟨a, _⟩
        · exact a
        · omega
      have hap : h ∉ s.appM l := fun e => by have := hJ.appM l h e; omega
      rw [applies_acc1W Mk ab s h d l hb hne hm0 hacc hw hl hap,
        applies_acc1W Mk true s h d l hb hne hm0 hacc hw hl hap]
      have hI : Inv (acc1W s h d l) := by
        have := inv_applies Mk true (Sum.inr h) s hJ.inv
        rwa [applies_acc1W Mk true s h d l hb hne hm0 hacc hw hl hap] at this
      refine ⟨rfl, rfl, J_acc1W hS hJ hI ml hml' hl hle hacc hd, ?_⟩
      have hcW : ∀ y, cW Mk μW (acc1W s h d l) y ⊆ cW Mk μW s y := fun y => subset_refl _
      have hcM : ∀ x, cM Mk μ (acc1W s h d l) x ⊆ cM Mk μ s x := by
        intro x y hy
        simp only [cM, acc1W, Finset.mem_filter, Function.update_apply] at hy ⊢
        split_ifs at hy with hx hx'
        · subst hx
          exact ⟨(Finset.mem_erase.1 hy.1).2, hy.2⟩
        · subst hx'
          obtain ⟨h1, h2⟩ := hy
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · exact absurd h2 hnc
          · exact ⟨h1, h2⟩
        · exact hy
      refine meas_lt1 (cnt_ltM hcM hcW l ?_)
      rw [Finset.ssubset_iff_of_subset (hcM l)]
      refine ⟨h, ?_, ?_⟩
      · simp only [cM, Finset.mem_filter]
        exact ⟨((hJ.inv l h).2.1 ml).1, hlm⟩
      · simp [cM, acc1W]
    · exfalso
      have := hrej d hb
      rw [hm0] at this
      omega
  · have hmu : μW h ≠ some d := by
      intro e
      have e' := (hS.hW d h).2 e
      apply hacc
      rcases e2 : s.mateM d with _ | h'
      · exact hS.irM' e'
      · exfalso
        have := noBadAtD h' e2
        rw [e'] at this
        cases this
        exact hne' e2
    have hlt := rW_lt_of_le_ne Mk h _ _ hle (Ne.symm hmu)
    rw [applies_rejW Mk ab s h d hb hne hacc, applies_rejW Mk true s h d hb hne hacc]
    have hI : Inv (rejW s h d) := by
      have := inv_applies Mk true (Sum.inr h) s hJ.inv
      rwa [applies_rejW Mk true s h d hb hne hacc] at this
    refine ⟨rfl, rfl, J_rejW hS hJ hI hmu hle, ?_⟩
    have hcW : ∀ y, cW Mk μW (rejW s h d) y ⊆ cW Mk μW s y := by
      intro y x hx
      simp only [cW, rejW, Finset.mem_filter, Function.update_apply] at hx ⊢
      split_ifs at hx with hy
      · subst hy; exact ⟨(Finset.mem_erase.1 hx.1).2, hx.2⟩
      · exact hx
    have hcM : ∀ x, cM Mk μ (rejW s h d) x ⊆ cM Mk μ s x := by
      intro x y hy
      simp only [cM, rejW, Finset.mem_filter, Function.update_apply] at hy ⊢
      split_ifs at hy with hx
      · subst hx
        obtain ⟨h1, h2⟩ := hy
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd h2 (hS.notAbove' hlt)
        · exact ⟨h1, h2⟩
      · exact hy
    refine meas_lt1 (cnt_ltW hcM hcW h ?_)
    rw [Finset.ssubset_iff_of_subset (hcW h)]
    exact ⟨d, by simp [cW, hmem, hlt], by simp [cW, rejW]⟩

end

/-! ### Existence of a good agent, and the end state -/

section
variable {Mk : Market D H} {μ : Assignment D H} {μW : H → Option D} {s : State D H}

lemma bestM_le_mu (hJ : J Mk μ μW s) (d : D) :
    Mk.docRank d (bestM Mk d (s.budM d)) ≤ Mk.docRank d (μ d) :=
  bestM_le Mk d (s.budM d) (μ d) (by
    rcases e : μ d with _ | h'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hJ.bud d h' e).1))

lemma bestW_le_mu (hS : SC Mk μ μW) (hJ : J Mk μ μW s) (h : H) :
    Mk.hospRank h (bestW Mk h (s.budW h)) ≤ Mk.hospRank h (μW h) :=
  bestW_le Mk h (s.budW h) (μW h) (by
    rcases e : μW h with _ | d'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hJ.bud d' h ((hS.hW d' h).2 e)).2))

lemma exists_good (hS : SC Mk μ μW) (hJ : J Mk μ μW s) (hns : ¬ Stopped Mk s) :
    ∃ a, Good Mk μ μW s a := by
  by_cases hnb : NoBad μ s
  · unfold Stopped at hns
    rw [not_and_or] at hns
    rcases hns with hns | hns
    · push Not at hns
      obtain ⟨d, hU⟩ := hns
      rcases hm : s.mateM d with _ | l
      · exact ⟨Sum.inl d, hU, Or.inl ⟨hm, hnb⟩⟩
      have hμ : μ d = some l := hnb d l hm
      by_cases hr : ∀ h, bestM Mk d (s.budM d) = some h →
          Mk.hospRank h (s.mateW h) ≤ Mk.hospRank h (some d)
      · exact ⟨Sum.inl d, hU, Or.inr (Or.inr ⟨hnb, hr⟩)⟩
      push Not at hr
      obtain ⟨h, hb, hacc⟩ := hr
      have hlt : Mk.docRank d (some h) < Mk.docRank d (μ d) := by
        rw [hb, hm] at hU; rw [hμ]; exact hU
      have hw : s.mateW h = none := by
        rcases e : s.mateW h with _ | d'
        · rfl
        exfalso
        have hW' := (hS.hW d' h).1 (hnb d' h (((hJ.inv d' h).2.2).2 e))
        rw [e, ← hW'] at hacc
        exact hS.notAbove hlt hacc
      rw [hw] at hacc
      obtain ⟨b, hbμ⟩ : ∃ b, μW h = some b := by
        rcases e : μW h with _ | b
        · have := hS.nb d h hlt hacc; rw [e] at this; omega
        · exact ⟨b, rfl⟩
      have hμb := (hS.hW b h).2 hbμ
      have hmb : s.mateM b = none := by
        rcases e2 : s.mateM b with _ | h''
        · rfl
        exfalso
        have := hnb b h'' e2
        rw [hμb] at this; cases this
        rw [((hJ.inv b h).2.2).1 e2] at hw; cases hw
      refine ⟨Sum.inl b, ?_, Or.inl ⟨hmb, hnb⟩⟩
      have := bestM_le_mu hJ b
      rw [hμb] at this
      rw [hmb]
      exact lt_of_le_of_lt this (hS.irM' hμb)
    · push Not at hns
      obtain ⟨h, hU⟩ := hns
      rcases hw : s.mateW h with _ | l
      · exact ⟨Sum.inr h, hU, Or.inl ⟨hw, hnb⟩⟩
      have ml := ((hJ.inv l h).2.2).2 hw
      have hμ : μW h = some l := (hS.hW l h).1 (hnb l h ml)
      by_cases hr : ∀ d, bestW Mk h (s.budW h) = some d →
          Mk.docRank d (s.mateM d) ≤ Mk.docRank d (some h)
      · exact ⟨Sum.inr h, hU, Or.inr (Or.inr ⟨hnb, hr⟩)⟩
      push Not at hr
      obtain ⟨d, hb, hacc⟩ := hr
      have hlt : Mk.hospRank h (some d) < Mk.hospRank h (μW h) := by
        rw [hb, hw] at hU; rw [hμ]; exact hU
      have hm : s.mateM d = none := by
        rcases e : s.mateM d with _ | h'
        · rfl
        exfalso
        have hμ' := hnb d h' e
        rw [e, ← hμ'] at hacc
        exact hS.notAbove' hlt hacc
      rw [hm] at hacc
      obtain ⟨c, hcμ⟩ : ∃ c, μ d = some c := by
        rcases e : μ d with _ | c
        · have := hS.nb' hlt hacc; rw [e] at this; omega
        · exact ⟨c, rfl⟩
      have hμc := (hS.hW d c).1 hcμ
      have hwc : s.mateW c = none := by
        rcases e2 : s.mateW c with _ | x
        · rfl
        exfalso
        have mx := ((hJ.inv x c).2.2).2 e2
        have := (hS.hW x c).1 (hnb x c mx)
        rw [hμc] at this; cases this
        rw [mx] at hm; cases hm
      refine ⟨Sum.inr c, ?_, Or.inl ⟨hwc, hnb⟩⟩
      have := bestW_le_mu hS hJ c
      rw [hμc] at this
      rw [hwc]
      exact lt_of_le_of_lt this (hS.irW' hμc)
  · unfold NoBad at hnb
    push Not at hnb
    obtain ⟨d, h, e, hn⟩ := hnb
    have hw := ((hJ.inv d h).2.2).1 e
    rcases hJ.bad d h e hn with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨Sum.inr h, ?_, Or.inr (Or.inl ⟨d, hw, fun e2 => hn ((hS.hW d h).2 e2), b⟩)⟩
      rw [hw]; exact lt_of_le_of_lt (bestW_le_mu hS hJ h) b
    · refine ⟨Sum.inl d, ?_, Or.inr (Or.inl ⟨h, e, hn, b⟩)⟩
      rw [e]; exact lt_of_le_of_lt (bestM_le_mu hJ d) b

lemma final (hS : SC Mk μ μW) (hJ : J Mk μ μW s) (hst : Stopped Mk s) : s.mateM = μ := by
  funext d
  have h1 := le_trans (hst.1 d) (bestM_le_mu hJ d)
  by_contra hne
  rcases e : s.mateM d with _ | h
  · rw [e] at h1 hne
    exact hne (Mk.docRank_injective d (le_antisymm h1 (hS.irM d)))
  · rw [e] at h1 hne
    have hw := ((hJ.inv d h).2.2).1 e
    rcases hJ.bad d h e (Ne.symm hne) with ⟨a, b⟩ | ⟨a, b⟩
    · have h2 := le_trans (hst.2 h) (bestW_le_mu hS hJ h)
      rw [hw] at h2
      omega
    · omega

lemma J_init : J Mk μ μW (State.init D H) where
  inv := inv_init
  bud := by intro d h _; simp [State.init]
  appW := by intro d h e; simp [State.init] at e
  appM := by intro d h e; simp [State.init] at e
  acc := by intro d h e; simp [State.init] at e
  bad := by intro d h e; simp [State.init] at e
  one := by intro d h _ _ e; simp [State.init] at e

lemma J_congr (hJ : J Mk μ μW s) (st : List (D ⊕ H)) (r : ℕ) :
    J Mk μ μW { s with stack := st, round := r } :=
  ⟨hJ.inv, hJ.bud, hJ.appW, hJ.appM, hJ.acc, hJ.bad, hJ.one⟩

end

/-! ### The controlled run and the order Φ -/

section
variable (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (a0 : D ⊕ H)

noncomputable def ctrl (s : State D H) : D ⊕ H :=
  by classical exact if hg : ∃ a, Good Mk μ μW s a then Classical.choose hg else a0

noncomputable def T : ℕ → State D H
  | 0 => State.init D H
  | k + 1 =>
    if Stopped Mk (T k) then T k else
      { (applies Mk true (ctrl Mk μ μW a0 (T k)) (T k)).1 with
          stack := [], round := (T k).round + 1 }

variable {Mk μ μW}

lemma good_ctrl (hS : SC Mk μ μW) {s : State D H} (hJ : J Mk μ μW s) (hns : ¬ Stopped Mk s) :
    Good Mk μ μW s (ctrl Mk μ μW a0 s) := by
  have hg := exists_good hS hJ hns
  unfold ctrl
  simp only [dif_pos hg]
  exact Classical.choose_spec hg

lemma step_ctrl (hS : SC Mk μ μW) {s : State D H} (hJ : J Mk μ μW s) (hns : ¬ Stopped Mk s)
    (ab : Bool) :
    (applies Mk ab (ctrl Mk μ μW a0 s) s).2 = [] ∧
      (applies Mk ab (ctrl Mk μ μW a0 s) s).1 = (applies Mk true (ctrl Mk μ μW a0 s) s).1 ∧
      J Mk μ μW (applies Mk true (ctrl Mk μ μW a0 s) s).1 ∧
      meas Mk μ μW (applies Mk true (ctrl Mk μ μW a0 s) s).1 < meas Mk μ μW s := by
  have hg := good_ctrl a0 hS hJ hns
  generalize ctrl Mk μ μW a0 s = a at hg ⊢
  rcases a with d | h
  · exact stepM hS hJ hg ab
  · exact stepW hS hJ hg ab

lemma T_J (hS : SC Mk μ μW) (k : ℕ) : J Mk μ μW (T Mk μ μW a0 k) := by
  induction k with
  | zero => exact J_init
  | succ k ih =>
    by_cases hs : Stopped Mk (T Mk μ μW a0 k)
    · simp only [T, if_pos hs]; exact ih
    · simp only [T, if_neg hs]
      exact J_congr (step_ctrl a0 hS ih hs true).2.2.1 _ _

lemma T_stack (k : ℕ) : (T Mk μ μW a0 k).stack = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hs : Stopped Mk (T Mk μ μW a0 k)
    · simp only [T, if_pos hs]; exact ih
    · simp only [T, if_neg hs]

lemma T_round (k : ℕ) (hns : ¬ Stopped Mk (T Mk μ μW a0 k)) : (T Mk μ μW a0 k).round = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hs : Stopped Mk (T Mk μ μW a0 k)
    · simp only [T, if_pos hs] at hns; exact absurd hs hns
    · simp only [T, if_neg hs]
      rw [ih hs]

lemma T_meas (hS : SC Mk μ μW) (k : ℕ) (hns : ¬ Stopped Mk (T Mk μ μW a0 k)) :
    meas Mk μ μW (T Mk μ μW a0 (k + 1)) < meas Mk μ μW (T Mk μ μW a0 k) := by
  simp only [T, if_neg hns]
  exact (step_ctrl a0 hS (T_J a0 hS k) hns true).2.2.2

lemma T_stop (hS : SC Mk μ μW) : ∃ K, Stopped Mk (T Mk μ μW a0 K) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k, meas Mk μ μW (T Mk μ μW a0 k) + k ≤ meas Mk μ μW (T Mk μ μW a0 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := T_meas a0 hS k (hcon k)
      omega
  have := key (meas Mk μ μW (T Mk μ μW a0 0) + 1)
  omega

lemma T_frozen (K : ℕ) (hK : Stopped Mk (T Mk μ μW a0 K)) (j : ℕ) :
    T Mk μ μW a0 (K + j) = T Mk μ μW a0 K := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    simp only [T]
    rw [ih, if_pos hK]

end

section
variable (Mk : Market D H) (μ : Assignment D H) (μW : H → Option D) (a0 : D ⊕ H)

noncomputable def rr (k : ℕ) : D ⊕ H :=
  (Fintype.equivFin (D ⊕ H)).symm
    ⟨k % Fintype.card (D ⊕ H), Nat.mod_lt _ (Fintype.card_pos_iff.2 ⟨a0⟩)⟩

noncomputable def Phi (k : ℕ) : D ⊕ H :=
  if Stopped Mk (T Mk μ μW a0 k) then rr a0 k else ctrl Mk μ μW a0 (T Mk μ μW a0 k)

variable {Mk μ μW}

lemma Phi_admissible (hS : SC Mk μ μW) : IsAdmissible (Phi Mk μ μW a0) := by
  intro a n
  obtain ⟨K, hK⟩ := T_stop a0 hS
  set c := Fintype.card (D ⊕ H)
  have hc : 0 < c := Fintype.card_pos_iff.2 ⟨a0⟩
  refine ⟨c * (n + K) + (Fintype.equivFin (D ⊕ H) a).val, ?_, ?_⟩
  · have : n + K ≤ c * (n + K) := Nat.le_mul_of_pos_left _ hc
    omega
  · have hk : Stopped Mk (T Mk μ μW a0 (c * (n + K) + (Fintype.equivFin (D ⊕ H) a).val)) := by
      have : c * (n + K) + (Fintype.equivFin (D ⊕ H) a).val = K + (c * (n + K) + (Fintype.equivFin (D ⊕ H) a).val - K) := by
        have : n + K ≤ c * (n + K) := Nat.le_mul_of_pos_left _ hc
        omega
      rw [this, T_frozen a0 K hK]
      exact hK
    simp only [Phi, if_pos hk, rr]
    have hmod : (c * (n + K) + (Fintype.equivFin (D ⊕ H) a).val) % c = (Fintype.equivFin (D ⊕ H) a).val := by
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Fintype.equivFin (D ⊕ H) a).isLt
    have : (⟨(c * (n + K) + (Fintype.equivFin (D ⊕ H) a).val) % c, Nat.mod_lt _ hc⟩ : Fin c) = Fintype.equivFin (D ⊕ H) a := Fin.ext hmod
    rw [this]
    exact (Fintype.equivFin (D ⊕ H)).symm_apply_apply a

lemma run_eq (hS : SC Mk μ μW) (ord : ℕ → Bool) (t : ℕ) :
    run Mk (Phi Mk μ μW a0) ord t = T Mk μ μW a0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step Mk (Phi Mk μ μW a0) (ord t) (run Mk (Phi Mk μ μW a0) ord t) = T Mk μ μW a0 (t + 1)
    rw [ih]
    by_cases hs : Stopped Mk (T Mk μ μW a0 t)
    · simp only [step, T, if_pos hs]
    · have hJ := T_J a0 hS t
      obtain ⟨p, q, -, -⟩ := step_ctrl a0 hS hJ hs (ord t)
      have hst := T_stack (Mk := Mk) (μ := μ) (μW := μW) a0 t
      have hr := T_round a0 t hs
      have hP : Phi Mk μ μW a0 (T Mk μ μW a0 t).round = ctrl Mk μ μW a0 (T Mk μ μW a0 t) := by
        rw [hr]; simp only [Phi, if_neg hs]
      unfold step
      rw [if_neg hs]
      split
      · rename_i heq
        simp only [T, if_neg hs]
        rw [hP, p, q]
      · rename_i i rest heq
        rw [hst] at heq; cases heq

end

end DworczakDACC.Claim4

open RuralHospitals DworczakDACC DworczakDACC.Claim4 in
theorem solution {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (Mk : Market D H) (hcap : ∀ h, Mk.capacity h = 1) [Nonempty (D ⊕ H)]
    (μ : Assignment D H) (hμ : Mk.IsStable μ) :
    ∃ Φ : ℕ → D ⊕ H, IsAdmissible Φ ∧
      ∀ ord : ℕ → Bool, IsOutcome Mk Φ ord μ ∧ ∀ t, (run Mk Φ ord t).stack = [] := by
  have hS := sc_of_stable Mk hcap μ hμ
  let a0 : D ⊕ H := Classical.arbitrary _
  refine ⟨Phi Mk μ (muW μ) a0, Phi_admissible a0 hS, fun ord => ⟨?_, fun t => ?_⟩⟩
  · obtain ⟨K, hK⟩ := T_stop a0 hS
    refine ⟨K, ?_, ?_⟩
    · rw [run_eq a0 hS]; exact hK
    · rw [run_eq a0 hS]; exact final hS (T_J a0 hS K) hK
  · rw [run_eq a0 hS]; exact T_stack (Mk := Mk) (μ := μ) (μW := muW μ) a0 t
