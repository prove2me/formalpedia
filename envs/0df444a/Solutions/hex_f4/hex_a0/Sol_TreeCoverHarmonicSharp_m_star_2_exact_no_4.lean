-- Prove2me | solution 1 for TreeCoverHarmonicSharp.m_star_2_exact_no_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:07:14.286993+00:00
-- url     : https://prove2.me/submissions/a35e68bb-fdc6-4fa6-8780-e20a742d7478

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_f0.hex_9b.Thm_TreeCoverHarmonicSharp_countOcc_sum
import Theorems.hex_40.hex_c2.Thm_TreeCoverHarmonicSharp_mkRank4_inj

open TreeCoverHarmonicSharp

theorem solution (V : Fin 4 → Fin 2 → Fin 4) : ¬ validL2m4 V := by
  intro hval
  have hself : ∀ x : Fin 4, V x 0 = x ∨ V x 1 = x := by
    intro x
    let pos : Fin 4 → Nat := fun h => if h = x then 0 else h.val + 1
    have hinj : ∀ a b, pos a = pos b → a = b := by
      intro a b hab
      dsimp [pos] at hab
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] at hab
      · rw [ha, hb]
      · exact Fin.ext hab
    rcases hval pos hinj with ⟨u0, u1, hcov⟩
    rcases hcov x with ⟨h0, hp0⟩ | ⟨h1, hp1⟩
    · left
      have hu : u0 = x := by
        by_cases hne : u0 = x
        · exact hne
        · dsimp [pos] at hp0; simp [hne] at hp0
      rw [hu] at h0; exact h0
    · right
      have hu : u1 = x := by
        by_cases hne : u1 = x
        · exact hne
        · dsimp [pos] at hp1; simp [hne] at hp1
      rw [hu] at h1; exact h1
  have hrun : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (V a 0 = a ∧ ∃ u1 : Fin 4,
        (V b 0 = a ∨ (V b 1 = u1 ∧ (u1 = a ∨ u1 = b))) ∧
        (V c 0 = a ∨ (V c 1 = u1 ∧ (u1 = a ∨ u1 = b ∨ u1 = c))) ∧
        (V d 0 = a ∨ V d 1 = u1)) ∨
      (V a 1 = a ∧ ∃ u0 : Fin 4,
        (V b 1 = a ∨ (V b 0 = u0 ∧ (u0 = a ∨ u0 = b))) ∧
        (V c 1 = a ∨ (V c 0 = u0 ∧ (u0 = a ∨ u0 = b ∨ u0 = c))) ∧
        (V d 1 = a ∨ V d 0 = u0)) := by
    intro a b c d hab hac had hbc hbd hcd
    rcases hval (mkRank4 a b c d) (mkRank4_inj a b c d hab hac had hbc hbd hcd) with ⟨u0, u1, hcov⟩
    have ha0 : mkRank4 a b c d a = 0 := by simp [mkRank4]
    have hb1 : mkRank4 a b c d b = 1 := by simp [mkRank4, Ne.symm hab]
    have hc2 : mkRank4 a b c d c = 2 := by simp [mkRank4, Ne.symm hac, Ne.symm hbc]
    have hlt0 : ∀ u : Fin 4, mkRank4 a b c d u ≤ 0 → u = a := by
      intro u hu; exact mkRank4_inj a b c d hab hac had hbc hbd hcd u a (by omega)
    have hlt1 : ∀ u : Fin 4, mkRank4 a b c d u ≤ 1 → u = a ∨ u = b := by
      intro u hu
      have : mkRank4 a b c d u = 0 ∨ mkRank4 a b c d u = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (mkRank4_inj a b c d hab hac had hbc hbd hcd u a (by omega))
      · exact Or.inr (mkRank4_inj a b c d hab hac had hbc hbd hcd u b (by omega))
    have hlt2 : ∀ u : Fin 4, mkRank4 a b c d u ≤ 2 → u = a ∨ u = b ∨ u = c := by
      intro u hu
      have : mkRank4 a b c d u = 0 ∨ mkRank4 a b c d u = 1 ∨ mkRank4 a b c d u = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact Or.inl (mkRank4_inj a b c d hab hac had hbc hbd hcd u a (by omega))
      · exact Or.inr (Or.inl (mkRank4_inj a b c d hab hac had hbc hbd hcd u b (by omega)))
      · exact Or.inr (Or.inr (mkRank4_inj a b c d hab hac had hbc hbd hcd u c (by omega)))
    rcases hcov a with ⟨haV, hap⟩ | ⟨haV, hap⟩
    · have hu0 : u0 = a := hlt0 u0 (by omega)
      subst hu0; left; refine ⟨haV, u1, ?_, ?_, ?_⟩
      · rcases hcov b with ⟨hbV, _⟩ | ⟨hbV, hbp⟩
        · exact Or.inl hbV
        · exact Or.inr ⟨hbV, hlt1 u1 (by omega)⟩
      · rcases hcov c with ⟨hcV, _⟩ | ⟨hcV, hcp⟩
        · exact Or.inl hcV
        · exact Or.inr ⟨hcV, hlt2 u1 (by omega)⟩
      · rcases hcov d with ⟨hdV, _⟩ | ⟨hdV, _⟩
        · exact Or.inl hdV
        · exact Or.inr hdV
    · have hu1 : u1 = a := hlt0 u1 (by omega)
      subst hu1; right; refine ⟨haV, u0, ?_, ?_, ?_⟩
      · rcases hcov b with ⟨hbV, hbp⟩ | ⟨hbV, _⟩
        · exact Or.inr ⟨hbV, hlt1 u0 (by omega)⟩
        · exact Or.inl hbV
      · rcases hcov c with ⟨hcV, hcp⟩ | ⟨hcV, _⟩
        · exact Or.inr ⟨hcV, hlt2 u0 (by omega)⟩
        · exact Or.inl hcV
      · rcases hcov d with ⟨hdV, _⟩ | ⟨hdV, _⟩
        · exact Or.inr hdV
        · exact Or.inl hdV
  -- Core lemma: for ANY distinct x, p, q, w, x appears ≥ 3 times among those 4 rows!
  have hge3_core : ∀ x p q w : Fin 4,
      x ≠ p → x ≠ q → x ≠ w → p ≠ q → p ≠ w → q ≠ w →
      3 ≤ (if V x 0 = x then 1 else 0) + (if V x 1 = x then 1 else 0) +
          (if V p 0 = x then 1 else 0) + (if V p 1 = x then 1 else 0) +
          (if V q 0 = x then 1 else 0) + (if V q 1 = x then 1 else 0) +
          (if V w 0 = x then 1 else 0) + (if V w 1 = x then 1 else 0) := by
    intro x p q w hxp hxq hxw hpq hpw hqw
    -- Helper for Case 2: if V x r = x, V x (1-r) ≠ x, and two distinct elements a, b ∈ {p,q,w}
    -- both satisfy V a 0 ≠ x, V a 1 ≠ x, V b 0 ≠ x, V b 1 ≠ x, contradiction!
    have h_case2_col0 : ∀ a b c : Fin 4,
        x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b ≠ c →
        V x 1 ≠ x → V a 0 ≠ x → V a 1 ≠ x → V b 0 ≠ x → V b 1 ≠ x → False := by
      intro a b c hxa hxb hxc hab hac hbc hx1 ha0 ha1 hb0 hb1
      have r1 := hrun x a b c hxa hxb hxc hab hac hbc
      have r2 := hrun x b a c hxb hxa hxc (Ne.symm hab) hbc hac
      have hvb_a : V b 1 = a := by
        rcases r1 with ⟨_, u1, hb, hc, _⟩ | ⟨hbad, _⟩
        · rcases hb with h0 | ⟨h1, hu⟩
          · exact absurd h0 ha0
          · rcases hu with rfl | rfl
            · exact absurd h1 ha1
            · rcases hc with h0' | ⟨h1', _⟩
              · exact absurd h0' hb0
              · exact h1'
        · exact absurd hbad hx1
      have hvb_b : V b 1 = b := by
        rcases r2 with ⟨_, u1, hb, _, _⟩ | ⟨hbad, _⟩
        · rcases hb with h0 | ⟨h1, hu⟩
          · exact absurd h0 hb0
          · rcases hu with rfl | rfl
            · exact absurd h1 hb1
            · exact h1
        · exact absurd hbad hx1
      exact hab (hvb_a.symm.trans hvb_b)
    have h_case2_col1 : ∀ a b c : Fin 4,
        x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b ≠ c →
        V x 0 ≠ x → V a 0 ≠ x → V a 1 ≠ x → V b 0 ≠ x → V b 1 ≠ x → False := by
      intro a b c hxa hxb hxc hab hac hbc hx0 ha0 ha1 hb0 hb1
      have r1 := hrun x a b c hxa hxb hxc hab hac hbc
      have r2 := hrun x b a c hxb hxa hxc (Ne.symm hab) hbc hac
      have hvb_a : V b 0 = a := by
        rcases r1 with ⟨hbad, _⟩ | ⟨_, u0, hb, hc, _⟩
        · exact absurd hbad hx0
        · rcases hb with h1 | ⟨h0, hu⟩
          · exact absurd h1 ha1
          · rcases hu with rfl | rfl
            · exact absurd h0 ha0
            · rcases hc with h1' | ⟨h0', _⟩
              · exact absurd h1' hb1
              · exact h0'
      have hvb_b : V b 0 = b := by
        rcases r2 with ⟨hbad, _⟩ | ⟨_, u0, hb, _, _⟩
        · exact absurd hbad hx0
        · rcases hb with h1 | ⟨h0, hu⟩
          · exact absurd h1 hb1
          · rcases hu with rfl | rfl
            · exact absurd h0 hb0
            · exact h0
      exact hab (hvb_a.symm.trans hvb_b)
    by_cases hx0 : V x 0 = x <;> by_cases hx1 : V x 1 = x <;>
      by_cases hp0 : V p 0 = x <;> by_cases hp1 : V p 1 = x <;>
      by_cases hq0 : V q 0 = x <;> by_cases hq1 : V q 1 = x <;>
      by_cases hw0 : V w 0 = x <;> by_cases hw1 : V w 1 = x
    all_goals
      try (simp only [hx0, hx1, hp0, hp1, hq0, hq1, hw0, hw1, ↓reduceIte]; omega)
    -- Only remaining goals have sum ≤ 2!
    -- When hx0 = false and hx1 = false: contradicts hself x!
    all_goals
      try (rcases hself x with h0 | h1; exact absurd h0 hx0; exact absurd h1 hx1)
    -- When hx0 = true and hx1 = false (at most 1 of p,q,w hits x): apply h_case2_col0!
    all_goals
      try exact absurd (h_case2_col0 q w p hxq hxw hxp hqw (Ne.symm hpq) (Ne.symm hpw) hx1 hq0 hq1 hw0 hw1) id
      try exact absurd (h_case2_col0 p w q hxp hxw hxq hpw hpq (Ne.symm hqw) hx1 hp0 hp1 hw0 hw1) id
      try exact absurd (h_case2_col0 p q w hxp hxq hxw hpq hpw hqw hx1 hp0 hp1 hq0 hq1) id
    -- When hx0 = false and hx1 = true (at most 1 of p,q,w hits x): apply h_case2_col1!
    all_goals
      try exact absurd (h_case2_col1 q w p hxq hxw hxp hqw (Ne.symm hpq) (Ne.symm hpw) hx0 hq0 hq1 hw0 hw1) id
      try exact absurd (h_case2_col1 p w q hxp hxw hxq hpw hpq (Ne.symm hqw) hx0 hp0 hp1 hw0 hw1) id
      try exact absurd (h_case2_col1 p q w hxp hxq hxw hpq hpw hqw hx0 hp0 hp1 hq0 hq1) id
    -- Only ONE remaining case: hx0 = true, hx1 = true, and all 6 of hp0..hw1 are false! (Case 1!)
    · exfalso
      have r1 := hrun x p q w hxp hxq hxw hpq hpw hqw
      have r3 := hrun x q p w hxq hxp hxw (Ne.symm hpq) hqw hpw
      have r5 := hrun x w p q hxw hxp hxq (Ne.symm hpw) (Ne.symm hqw) hpq
      have hw_p : V w 1 = p ∨ V w 0 = p := by
        rcases r1 with ⟨_, u1, hb, _, hd⟩ | ⟨_, u0, hb, _, hd⟩
        · rcases hb with h0 | ⟨h1, hu⟩
          · exact absurd h0 hp0
          · rcases hu with rfl | rfl
            · exact absurd h1 hp1
            · rcases hd with h0' | h1'
              · exact absurd h0' hw0
              · exact Or.inl h1'
        · rcases hb with h1 | ⟨h0, hu⟩
          · exact absurd h1 hp1
          · rcases hu with rfl | rfl
            · exact absurd h0 hp0
            · rcases hd with h1' | h0'
              · exact absurd h1' hw1
              · exact Or.inr h0'
      have hw_q : V w 1 = q ∨ V w 0 = q := by
        rcases r3 with ⟨_, u1, hb, _, hd⟩ | ⟨_, u0, hb, _, hd⟩
        · rcases hb with h0 | ⟨h1, hu⟩
          · exact absurd h0 hq0
          · rcases hu with rfl | rfl
            · exact absurd h1 hq1
            · rcases hd with h0' | h1'
              · exact absurd h0' hw0
              · exact Or.inl h1'
        · rcases hb with h1 | ⟨h0, hu⟩
          · exact absurd h1 hq1
          · rcases hu with rfl | rfl
            · exact absurd h0 hq0
            · rcases hd with h1' | h0'
              · exact absurd h1' hw1
              · exact Or.inr h0'
      have hw_w : V w 1 = w ∨ V w 0 = w := by
        rcases r5 with ⟨_, u1, hb, _, _⟩ | ⟨_, u0, hb, _, _⟩
        · rcases hb with h0 | ⟨h1, hu⟩
          · exact absurd h0 hw0
          · rcases hu with rfl | rfl
            · exact absurd h1 hw1
            · exact Or.inl h1
        · rcases hb with h1 | ⟨h0, hu⟩
          · exact absurd h1 hw1
          · rcases hu with rfl | rfl
            · exact absurd h0 hw0
            · exact Or.inr h0
      rcases hw_p with a1 | a0 <;> rcases hw_q with b1 | b0 <;> rcases hw_w with c1 | c0
      · exact hpq (a1.symm.trans b1)
      · exact hpq (a1.symm.trans b1)
      · exact hpw (a1.symm.trans c1)
      · exact hqw (b0.symm.trans c0)
      · exact hqw (b1.symm.trans c1)
      · exact hpw (a0.symm.trans c0)
      · exact hpq (a0.symm.trans b0)
      · exact hpq (a0.symm.trans b0)
  have hc0 : 3 ≤ countOcc V 0 := by
    unfold countOcc
    have h := hge3_core 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hc1 : 3 ≤ countOcc V 1 := by
    unfold countOcc
    have h := hge3_core 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hc2 : 3 ≤ countOcc V 2 := by
    unfold countOcc
    have h := hge3_core 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hc3 : 3 ≤ countOcc V 3 := by
    unfold countOcc
    have h := hge3_core 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hsum := countOcc_sum V
  omega
