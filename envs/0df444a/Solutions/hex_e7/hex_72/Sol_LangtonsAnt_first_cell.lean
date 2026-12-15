-- Prove2me | solution 1 for LangtonsAnt.first_cell
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:21.111395+00:00
-- url     : https://prove2.me/submissions/3076ae14-8bea-4f4b-8036-1879bce6d75a

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_d4.hex_91.Thm_LangtonsAnt_bpos_iter
import Theorems.hex_a8.hex_cf.Thm_LangtonsAnt_crunFast_blank_pos
import Theorems.hex_4f.hex_f9.Thm_LangtonsAnt_farCore_sound
import Theorems.hex_d8.hex_ba.Thm_LangtonsAnt_farSeen_true
import Theorems.hex_42.hex_91.Thm_LangtonsAnt_nearCore_sound
import Theorems.hex_20.hex_8c.Thm_LangtonsAnt_nearSeen_first

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ toks, checkNear t toks = true)
    (hF : ∀ j, j < P → ∃ toks, checkFar j toks = true)
    (a : Cell) (ta : Nat) (h0 : bpos ta = a) (hfirst : ∀ t, t < ta → bpos t ≠ a) :
    Good [a] ∧ ∀ t, ta ≤ t → ∀ b, (run t (ofCells [a])).pos = b → b ≠ a → Good [a, b] := by
  by_cases hlt : ta < P * 141
  · -- a near first cell
    obtain ⟨toks, h⟩ := hN ta hlt
    unfold checkNear at h
    rw [nearSeen_first (fun s hs => by rw [h0]; exact hfirst s hs), Bool.false_or,
      crunFast_blank_pos, h0] at h
    exact nearCore_sound h
  · -- a member of a far family
    have hj : (ta - P * 141) % P < P := Nat.mod_lt _ P_pos
    have hd : P * ((ta - P * 141) / P) + (ta - P * 141) % P = ta - P * 141 := Nat.div_add_mod _ _
    have eta : P * 141 + (ta - P * 141) % P + P * ((ta - P * 141) / P) = ta := by omega
    -- the cell is the base cell, moved by `n` periods
    have ea : bpos (P * 141 + (ta - P * 141) % P) + Cell.nsmul ((ta - P * 141) / P) Drift.mm.vec = a := by
      have key := bpos_iter hB ((ta - P * 141) / P) (P * 40 + (ta - P * 141) % P)
      have e1 : P * 101 + (P * 40 + (ta - P * 141) % P) + P * ((ta - P * 141) / P) = ta := by omega
      have e2 : P * 101 + (P * 40 + (ta - P * 141) % P) = P * 141 + (ta - P * 141) % P := by omega
      rw [e1, e2] at key
      rw [← key]
      exact h0
    obtain ⟨toks, h⟩ := hF _ hj
    unfold checkFar at h
    have hseen : farSeen ((ta - P * 141) % P) = false := by
      cases hs : farSeen ((ta - P * 141) % P) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨i, hi, e⟩ := farSeen_true hs
        have key := bpos_iter hB ((ta - P * 141) / P) i
        rw [e, ea] at key
        exact hfirst (P * 101 + i + P * ((ta - P * 141) / P)) (by omega) key
    rw [hseen, Bool.false_or, crunFast_blank_pos] at h
    have key := farCore_sound h ((ta - P * 141) / P)
    rw [ea, eta] at key
    exact key
