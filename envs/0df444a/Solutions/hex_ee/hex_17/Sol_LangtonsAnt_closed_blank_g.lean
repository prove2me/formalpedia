-- Prove2me | solution 1 for LangtonsAnt.closed_blank_g
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:44.715153+00:00
-- url     : https://prove2.me/submissions/7a7035df-d1a5-451b-b497-4b2015f177a7

import Definitions.hex_4b.hex_51.Def_LangtonsAnt_ThreeCellsBig
import Theorems.hex_d4.hex_91.Thm_LangtonsAnt_bpos_iter
import Theorems.hex_39.hex_1b.Thm_LangtonsAnt_check0_sound
import Theorems.hex_30.hex_5e.Thm_LangtonsAnt_farKids_sound
import Theorems.hex_d8.hex_ba.Thm_LangtonsAnt_farSeen_true
import Theorems.hex_ac.hex_ee.Thm_LangtonsAnt_firstAt_cons

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → (∀ s, s < t → bpos s ≠ bpos t) → Closed 2 [bpos t] (t + 1))
    (hF : ∀ j, j < P → farSeen j = true ∨ ∃ g kids, farKids j g = some kids ∧
      ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed 1 (boxAt K ρ) (t + 1)) :
    Closed 3 [] 0 := by
  refine ⟨⟨.mm, check0_sound hB⟩, ?_⟩
  intro z ta _ _ h0 hfirst
  have h0' : bpos ta = z := h0
  have hfirst' : ∀ s, s < ta → bpos s ≠ z := hfirst
  by_cases hlt : ta < P * 141
  · -- a near first cell
    have key := hN ta hlt (fun s hs => by rw [h0']; exact hfirst' s hs)
    rw [h0'] at key
    exact key
  · -- a member of a far family
    have hj : (ta - P * 141) % P < P := Nat.mod_lt _ P_pos
    have hd : P * ((ta - P * 141) / P) + (ta - P * 141) % P = ta - P * 141 := Nat.div_add_mod _ _
    -- the cell is the base cell, moved by `n` periods
    have ea : bpos (P * 141 + (ta - P * 141) % P) + Cell.nsmul ((ta - P * 141) / P) Drift.mm.vec = z := by
      have key := bpos_iter hB ((ta - P * 141) / P) (P * 40 + (ta - P * 141) % P)
      have e1 : P * 101 + (P * 40 + (ta - P * 141) % P) + P * ((ta - P * 141) / P) = ta := by omega
      have e2 : P * 101 + (P * 40 + (ta - P * 141) % P) = P * 141 + (ta - P * 141) % P := by omega
      rw [e1, e2] at key
      rw [← key]
      exact h0'
    have hseen : farSeen ((ta - P * 141) % P) = false := by
      cases hs : farSeen ((ta - P * 141) % P) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨i, hi, e⟩ := farSeen_true hs
        have key := bpos_iter hB ((ta - P * 141) / P) i
        rw [e, ea] at key
        exact hfirst' (P * 101 + i + P * ((ta - P * 141) / P)) (by omega) key
    rcases hF _ hj with hs | ⟨g, kids, hk, hall⟩
    · rw [hseen] at hs
      cases hs
    · have key := farKids_sound hk hall ((ta - P * 141) / P) ta
      rw [ea] at key
      exact key (firstAt_cons h0 hfirst)
