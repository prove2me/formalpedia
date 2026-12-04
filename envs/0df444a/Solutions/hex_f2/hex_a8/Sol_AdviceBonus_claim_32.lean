-- Prove2me | solution 1 for AdviceBonus.claim_32
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:18:28.057378+00:00
-- url     : https://prove2.me/submissions/13ec144c-1f0e-4b4f-a20c-94abdaae19db

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model
import Theorems.hex_25.hex_04.Thm_AdviceBonus_eq_36

open AdviceBonus

theorem solution (D : Dist) (w : ℝ) (hw : 0 < w) (f b : ℝ) (hb : 0 < b) (hbw : b < w) :
    (∃ Sf Sb : ℝ,
      HasDerivAt (fun x => salesA D w (x, b) (f, b)) Sf f ∧
      HasDerivAt (fun y => salesA D w (f, y) (f, b)) Sb b ∧
      Sf = 2 * Sb ∧
      ∀ df db : ℝ, Sf * df + Sb * db = 0 ↔ df = -(1 / 2) * db) ∧
    (∃ Sf Sb : ℝ,
      HasDerivAt (fun x => salesB D w (f, b) (x, b)) Sf f ∧
      HasDerivAt (fun y => salesB D w (f, b) (f, y)) Sb b ∧
      Sf = 2 * Sb ∧
      ∀ df db : ℝ, Sf * df + Sb * db = 0 ↔ df = -(1 / 2) * db) := by
  have h36 := AdviceBonus.eq_36 D w hw f b hb hbw
  dsimp only at h36
  rcases h36 with ⟨hpr1_fA, hpr1_bA, hprA2_fA, hprA2_bA, hpr1_fB, hpr1_bB, hprB2_fB, hprB2_bB, _⟩
  set a := q2A w (f, b) (f, b)
  set dPr2f := (4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a) / (4 * w)
  set dPr2b := (2 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a) / (4 * w)
  have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := by
    unfold a q2A clamp01
    exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩
  have hga : 0 < D.g a := D.pos a ha_icc
  have hghalf : 0 < D.g (1 / 2) := D.pos (1 / 2) (by norm_num)
  set Sb := -(D.g a / (4 * w)) + 2 * dPr2b
  set Sf := 0 + 2 * dPr2f
  have hSf_eq : Sf = 2 * Sb := by
    simp only [Sf, Sb, dPr2f, dPr2b]
    field_simp [hw.ne']
    ring
  have hSb_pos : 0 < Sb := by
    have hSb_rw : Sb = (4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a) / (4 * w) := by
      simp only [Sb, dPr2b]
      field_simp [hw.ne']
      ring
    rw [hSb_rw]
    apply div_pos _ (by linarith)
    have hsq : 0 ≤ 4 * D.g (1 / 2) * (1 - D.G a) ^ 2 := by positivity
    linarith
  have hiff : ∀ df db : ℝ, Sf * df + Sb * db = 0 ↔ df = -(1 / 2) * db := by
    intro df db
    rw [hSf_eq]
    have hfac : 2 * Sb * df + Sb * db = Sb * (2 * df + db) := by ring
    rw [hfac, mul_eq_zero, or_iff_right hSb_pos.ne']
    constructor <;> intro h <;> linarith
  refine ⟨⟨Sf, Sb, ?_, ?_, hSf_eq, hiff⟩, ⟨Sf, Sb, ?_, ?_, hSf_eq, hiff⟩⟩
  · exact hpr1_fA.add (hprA2_fA.const_mul 2)
  · exact hpr1_bA.add (hprA2_bA.const_mul 2)
  · exact hpr1_fB.add (hprB2_fB.const_mul 2)
  · exact hpr1_bB.add (hprB2_bB.const_mul 2)
