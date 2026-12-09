-- Prove2me | Theorems.hex_20.hex_0e.Thm_HKOT23_FiniteDecoder_word_program_parameter_envelopes
-- name    : HKOT23.FiniteDecoder.word_program_parameter_envelopes
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:20:47.155265+00:00
-- url     : https://prove2.me/theorems/200e7b24-de8d-504e-ae57-3796f5c7bdfa
-- title:
--   Polynomial and polylogarithmic parameter envelopes for the HKOT decoder
-- statement:
--   The walk, batch, and precision bounds give common polynomial envelopes for the finite arithmetic size and polylogarithmic envelopes for the word sizes.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

open Classical in
theorem HKOT23.FiniteDecoder.word_program_parameter_envelopes (C D : ℝ) (hC : 0 < C) (hD : 0 ≤ D) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ C ≤ A ∧
      ∀ (b h L f v g : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1),
        let d := (2:ℝ)^b
        let m := (2:ℝ)^h
        let x := d/τ
        let t := 1+Real.log x
        m ≤ C*x → (L:ℝ) ≤ C*((b:ℝ)+1)^k*(1+Real.log (1/τ)) →
        (g:ℝ) ≤ C*((b:ℝ)+1)^k → (f:ℝ)+(v:ℝ) ≤ D*t →
        let Z := A*t^(k+1)
        let X := A*x^(k+1)
        1 ≤ Z ∧ Z ≤ X ∧ (b:ℝ) ≤ Z ∧ (h:ℝ) ≤ Z ∧ (L:ℝ) ≤ Z ∧ (f:ℝ) ≤ Z ∧
          (v:ℝ) ≤ Z ∧ d ≤ X ∧ m ≤ X ∧ (g:ℝ) ≤ X := by sorry
